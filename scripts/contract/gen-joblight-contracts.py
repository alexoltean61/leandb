"""Render fixed Lean contracts for the JOB-light SQL catalog."""
import re

SQL_SOURCE = "src/joblight/joblight_no_agg.sql"

# Each SQL relation maps to an extracted record, a Db vector, and an output field prefix.
TABLES = {
  "title": ("Title", "titles", "t"),
  "cast_info": ("CastInfo", "cast_infos", "ci"),
  "movie_companies": ("MovieCompanies", "movie_companies", "mc"),
  "movie_info": ("MovieInfo", "movie_infos", "mi"),
  "movie_info_idx": ("MovieInfoIdx", "movie_info_idxs", "mi_idx"),
  "movie_keyword": ("MovieKeyword", "movie_keywords", "mk"),
}
IMPLEMENTATIONS = {
  "nested-loop": "", "hash-join": "HashJoin", "sort-merge": "SortMerge",
  "optimized": "Optimized",
}
SORTS = {"Std.I32": "int", "String": "string"}
CATALOG_HEADER = f"-- Generated from {SQL_SOURCE} by the JOB-light proof launcher."
COMPACT_CATALOG_HEADER = f"-- Generated from {SQL_SOURCE} and the extracted compact schema."
GENERIC_CATALOG_HEADER = f"-- Generated from {SQL_SOURCE} and the demo's integer column layout."
IDENT = r"[a-z_][a-z0-9_]*"
COLUMN = rf"{IDENT}\.{IDENT}"
CATALOG_QUERY = re.compile(r"SELECT\s+(.+?)\s+FROM\s+(.+?)\s+WHERE\s+(.+?)\s*;", re.I)
PREDICATE = re.compile(rf"({COLUMN})\s*([=<>])\s*({COLUMN}|-?[0-9]+)", re.I)


def catalog_query(sql):
  match = CATALOG_QUERY.fullmatch(sql.strip())
  if not match:
    raise ValueError("expected a JOB-light SELECT–FROM–WHERE statement")
  columns, relations, where = match.groups()
  projection = tuple(col.strip().lower() for col in columns.split(","))
  if any(not re.fullmatch(COLUMN, col) for col in projection):
    raise ValueError("SELECT must contain qualified column names")

  tables = {}
  for relation in relations.split(","):
    parts = relation.lower().split()
    if (len(parts) != 2 or parts[0] not in TABLES
        or not re.fullmatch(IDENT, parts[1])
        or parts[1] in tables or parts[0] in tables.values()):
      raise ValueError(f"unsupported or repeated FROM relation: {relation.strip()}")
    table, alias = parts
    tables[alias] = table

  predicates = []
  for condition in re.split(r"\s+AND\s+", where, flags=re.I):
    predicate = PREDICATE.fullmatch(condition.strip())
    if not predicate:
      raise ValueError(f"unsupported WHERE predicate: {condition}")
    left, op, right = predicate.groups()
    predicates.append((left.lower(), op, right.lower()))
  return projection, tables, predicates


def referenced_columns(projection, tables, predicates):
  columns = {table: set() for table in tables.values()}
  operands = set(projection)
  operands.update(operand for left, _, right in predicates for operand in (left, right) if "." in operand)
  for operand in operands:
    alias, column = operand.split(".")
    if alias not in tables:
      raise ValueError(f"unknown SQL table alias {alias}")
    columns[tables[alias]].add(column)
  return columns


def demo_compact_schema(projection, tables, predicates, columns):
  referenced = referenced_columns(projection, tables, predicates)
  if set(columns) != set(referenced):
    raise ValueError("the loader schema disagrees with the JOB-light SQL tables")
  rows = {}
  for table, fields in columns.items():
    names = [name for name, _ in fields]
    if (set(names) != referenced[table] or len(names) != len(set(names)) or "id" not in names
        or any(kind != "INTEGER" for _, kind in fields)):
      raise ValueError(f"expected the projected JOB-light integer columns for {table}")
    rows[table] = f"{TABLES[table][0]}Row", names
  output = [f"{TABLES[tables[alias]][2]}_{name}" for alias, name in (col.split(".") for col in projection)]
  if any(not col.endswith(".id") for col in projection) or len(output) != len(set(output)):
    raise ValueError("the JOB-light demo requires a projection of distinct non-null ID columns")
  return rows, output


def extracted_records(source, entry):
  """Read record fields and the input and result types of the Lean wrapper."""
  records = {}
  for record in re.finditer(
    r"(?m)^structure ([\w.]+) where\n((?:  \w+ : [^\n]+\n)+)", source
  ):
    records[record[1]] = dict(re.findall(r"(?m)^  (\w+) : (.+)$", record[2]))
  local_name = entry.split(".", 1)[1]
  wrapper = re.search(rf"(?m)^def {re.escape(local_name)}\s+([^=]*?)\s+:=", source)
  database = re.search(r"\(\w+\s*:\s*([\w.]+)\)", wrapper[1]) if wrapper else None
  result = re.search(r"Result\s*\(alloc\.vec\.Vec\s+([\w.]+)\)", wrapper[1]) if wrapper else None
  if not database or not result or database[1] not in records or result[1] not in records:
    raise ValueError("cannot identify the concrete result row or Db fields in Generated.lean")
  return records, database[1], result[1]


def sql_formula(projection, tables, predicates, fields):
  """Bind joined columns to the same FOL variable and retain strict inequalities."""
  sorts = {}
  for alias, name in tables.items():
    for column, sort in fields[name].items():
      if sort not in SORTS:
        raise ValueError(f"unsupported extracted column type {name}.{column}: {sort}")
      sorts[f"{alias}.{column}"] = SORTS[sort]

  # Every column is initially a distinct variable. Equality joins merge classes.
  variables = {column: column for column in sorts}

  def representative(column):
    while column != variables[column]:
      column = variables[column]
    return column

  for left, op, right in predicates:
    if left not in sorts:
      raise ValueError(f"unknown SQL column {left}")
    if "." in right:
      if right not in sorts or sorts[left] != sorts[right]:
        raise ValueError(f"unknown or incompatible SQL column {right}")
      if op == "=":
        variables[representative(right)] = representative(left)
      elif sorts[left] != "int":
        raise ValueError("ordered comparisons require integer columns")
    elif sorts[left] != "int" or not -(2**31) <= int(right) < 2**31:
      raise ValueError(f"integer literal {right} does not fit the type of {left}")
  if any(column not in sorts for column in projection):
    raise ValueError("SELECT references a missing extracted column")

  projected = {representative(column) for column in projection}
  constants = {}
  constraints = []
  for left, op, right in predicates:
    variable = representative(left)
    if "." in right:
      if op != "=":
        constraints.append((variable, op, representative(right)))
    elif op == "=" and variable not in projected and variable not in constants:
      constants[variable] = right
    else:
      constraints.append((variable, op, right))

  def operand(term):
    if term in constants:
      return constants[term]
    if term in sorts:
      return f"{term}: {sorts[term]}"
    return term

  comparisons = [
    f"{operand(left)} {op} {operand(right)}" for left, op, right in constraints
  ]

  atoms = []
  for alias, name in tables.items():
    args = [representative(f"{alias}.{column}") for column in fields[name]]
    atoms.append(f"Rel.{name}({', '.join(constants.get(arg, arg) for arg in args)})")
  selected = ", ".join(f"{representative(col)}: {sorts[col]}" for col in projection)
  return selected, " ∧\n    ".join(atoms + comparisons)


def render_catalog(query, implementation, lean_module, namespace, entry, sql, source):
  if implementation not in IMPLEMENTATIONS:
    raise ValueError(f"unknown catalog implementation {implementation}")
  projection, tables, predicates = catalog_query(sql)
  records, db_type, output_type = extracted_records(source, entry)
  if db_type != "schema.Db":
    raise ValueError("full-row wrapper must take schema.Db")
  row_type = output_type.rsplit(".", 1)[1]
  fields = {}
  abstractions = []
  database = []
  for name in tables.values():
    row, vector, _ = TABLES[name]
    if f"schema.{row}" not in records or records[db_type].get(vector) != f"alloc.vec.Vec schema.{row}":
      raise ValueError(f"extracted Db does not contain the expected {name} vector")
    fields[name] = records[f"schema.{row}"]
    mapped = ", ".join(f"↟x.{field}" for field in fields[name])
    abstractions.append(f"instance : RecordAbs {row} Rel.{name} where\n  abs x := ⟨{mapped}⟩")
    database.append(f"    | .{name} => ↟db.{vector}")

  spec_namespace = f"Joblight{IMPLEMENTATIONS[implementation]}Q{query}"
  spec = render_sql_spec(query, lean_module, namespace, spec_namespace, "Db",
    output_type, records[output_type], projection, tables,
    sql_formula(projection, tables, predicates, fields), fields, abstractions, database)
  fol = f"q{query}_fol"
  bounds = " *\n    ".join(f"db.{TABLES[name][1]}.val.length" for name in tables.values())
  contract = f"""{CATALOG_HEADER}
import VerifiedBespoke.Correctness
import {lean_module}.Spec

-- Proof solution: {spec_namespace}.q{query}_solution
open Aeneas Aeneas.Std
open scoped {spec_namespace}

namespace {spec_namespace}.ProofContract

abbrev ExpectedSolution :=
  letI : DBAbs {namespace}.schema.Db := {spec_namespace}.instDBAbsDb
  letI : RecordAbs {namespace}.{output_type} {spec_namespace}.{fol} :=
    {spec_namespace}.instRecordAbs{row_type}QueryQ{query}_fol
  CorrectnessSolution {entry} {spec_namespace}.{fol}

def expectedHyp (db : {namespace}.schema.Db) : Prop :=
  {bounds} ≤ Usize.max

end {spec_namespace}.ProofContract
"""
  return spec, contract


def render_sql_spec(query, lean_module, namespace, spec_namespace, db_type,
    output_type, output_fields, projection, tables, query_formula, fields, abstractions, database,
    capacity=""):
  output_namespace, _, row_type = output_type.rpartition(".")
  scope = f"{namespace}.{output_namespace}" if output_namespace else namespace
  selected, formula = query_formula
  projected_fields = [
    f"{TABLES[tables[alias]][2]}_{column}"
    for alias, column in (col.split(".") for col in projection)
  ]
  if list(output_fields) != projected_fields:
    raise ValueError(f"SQL projection disagrees with the extracted {row_type} fields")

  fol = f"q{query}_fol"
  relations = "\n".join(f"  | {name}" for name in tables.values())
  attributes = []
  for name in tables.values():
    attrs = ", ".join(
      f'⟨"{field}", .{"integer" if sort == "Std.I32" else "string"}⟩'
      for field, sort in fields[name].items()
    )
    attributes.append(f"    | .{name} =>\n      [{attrs}]")
  output_abstraction = ", ".join(f"↟r.{field}" for field in projected_fields)
  attr_cases = "\n".join(attributes)
  record_instances = "".join(f"{abstraction}\n\n" for abstraction in abstractions)
  database_cases = "\n".join(database)
  header = COMPACT_CATALOG_HEADER if capacity else CATALOG_HEADER
  return f"""{header}
import VerifiedBespoke.Abstraction
import {lean_module}.Generated

open Aeneas Aeneas.Std {scope}

namespace {spec_namespace}

inductive Rel where
{relations}
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
{attr_cases}

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

def {fol} : Query :=
  {{{{ ({selected}) |
    {formula} }}}}

{record_instances}instance instRecordAbs{row_type}QueryQ{query}_fol : RecordAbs {row_type} {fol} where
  abs r := ⟨{output_abstraction}⟩

instance instDBAbsDb : DBAbs {db_type} where
  abs db := Database.mk fun
{database_cases}

{capacity}end {spec_namespace}
"""


def compact_relation(name, records, db_type):
  _, vector, _ = TABLES[name]
  db = records[db_type]
  # The optimized CSV loaders use a scalar for <table>_ids and store pairs as
  # (movie_id, row id). Named records carry their column names in the extraction.
  if db.get(f"{name}_ids") == "alloc.vec.Vec Std.I32" and vector not in db:
    return f"{name}_ids", {"id": "Std.I32"}, {"id": ""}
  item = db.get(vector, "").removeprefix("alloc.vec.Vec ")
  if item == "(Std.I32 × Std.I32)" and name != "title":
    return vector, dict.fromkeys(("movie_id", "id"), "Std.I32"), {"movie_id": ".1", "id": ".2"}
  if item in records:
    fields = records[item]
    return vector, fields, {field: f".{field}" for field in fields}
  raise ValueError(f"unrecognized compact storage for SQL relation {name}")


def demo_join_capacity(tables, predicates, vectors, accessors, db_type, nullable):
  title, filters = compact_join_filters(tables, predicates, accessors, nullable)
  cases = []
  for alias, table in tables.items():
    row = "titleRow" if alias == title else "row"
    key = f"some {row}.id.val" if alias == title else f"{row}.movie_id.map (fun id => id.val)"
    if filters[alias]:
      condition = " ∧ ".join(filters[alias])
      key = f"if {condition} then\n      {key}\n    else none"
    cases.append(f"  | .{table} => db.{table}.val.filterMap fun {row} =>\n    {key}")

  ordered = [tables[title], *(name for alias, name in tables.items() if alias != title)]
  key_cases = "\n".join(cases)
  relations = ", ".join(f".{table}" for table in ordered)
  return compact_input_capacity(vectors, db_type) + f"""def qualifyingMovieIds (db : {db_type}) : Rel → List Int
{key_cases}

/-- Count a filtered equijoin on the common movie ID, including duplicate rows. -/
def joinCount (db : {db_type}) : List Rel → Nat
  | [] => 1
  | first :: rest =>
    let keys := qualifyingMovieIds db
    ((keys first).map fun movieId =>
      (rest.map fun rel => ((keys rel).filter (· == movieId)).length).prod).sum

/-- Every filtered join of two or more input relations, including the final join, fits in a vector. -/
def JoinCapacity (db : {db_type}) : Prop :=
  ∀ relations : List Rel,
    relations.Sublist [{relations}] →
    2 ≤ relations.length →
    joinCount db relations ≤ Usize.max

"""


def compact_join_filters(tables, predicates, accessors, nullable=()):
  """Validate the common join key and render each relation's local filters."""
  title = next((alias for alias, name in tables.items() if name == "title"), None)
  if title is None:
    raise ValueError("compact answer capacity requires a title-centered equijoin")
  expected = {frozenset((f"{title}.id", f"{alias}.movie_id")) for alias in tables if alias != title}
  joins = set()
  filters = {alias: [] for alias in tables}
  for left, op, right in predicates:
    alias, column = left.split(".")
    if "." in right:
      if op != "=":
        raise ValueError("compact answer capacity requires equality joins")
      joins.add(frozenset((left, right)))
    else:
      row = "titleRow" if alias == title else "row"
      table = tables[alias]
      field = f"{row}{accessors[table][column]}"
      if (table, column) in nullable:
        filters[alias].append(f"({field}.any fun value => decide (value.val {op} ({right}))) = true")
      else:
        filters[alias].append(f"({field}).val {op} ({right})")
  if joins != expected:
    raise ValueError("compact answer capacity requires joins from title.id to each movie_id")
  return title, filters


def compact_input_capacity(vectors, db_type):
  lengths = " ∧\n  ".join(f"db.{field}.val.length < Usize.max" for field in vectors.values())
  return f"""def InputCapacity (db : {db_type}) : Prop :=
  {lengths}

"""


def compact_capacity(tables, predicates, vectors, accessors, db_type):
  """Count bag rows for the catalog's title-centered equijoins, including duplicates."""
  title, filters = compact_join_filters(tables, predicates, accessors)
  leaves = [alias for alias in tables if alias != title]
  products = []
  for alias in leaves:
    name = tables[alias]
    match_key = f"row{accessors[name]['movie_id']} = titleRow{accessors['title']['id']}"
    condition = " ∧ ".join([match_key, *filters[alias]])
    products.append(f"(db.{vectors[name]}.val.filter fun row => decide ({condition})).length")
  if filters[title]:
    condition = " ∧ ".join(filters[title])
    product = " *\n      ".join(products) or "1"
    count = f"if {condition} then\n      {product}\n    else 0"
  else:
    count = " *\n    ".join(products) or "1"
  return compact_input_capacity(vectors, db_type) + f"""/-- Count matching rows with SQL bag multiplicities before abstraction to a set. -/
def answerCount (db : {db_type}) : Nat :=
  (db.{vectors["title"]}.val.map fun titleRow =>
    {count}).sum

def AnswerCapacity (db : {db_type}) : Prop :=
  answerCount db ≤ Usize.max

"""


def render_compact_catalog(query, implementation, lean_module, namespace, entry, sql, source):
  projection, tables, predicates = catalog_query(sql)
  records, db_type, output_type = extracted_records(source, entry)
  db_type_name = f"{namespace}.{db_type}"
  fields, vectors, accessors = {}, {}, {}
  database = []
  for name in tables.values():
    vectors[name], fields[name], accessors[name] = compact_relation(name, records, db_type)
    values = [f"↟row{suffix}" for suffix in accessors[name].values()]
    mapped = values[0] if len(values) == 1 else f"⟨{', '.join(values)}⟩"
    database.append(f"    | .{name} => List.toFinset (db.{vectors[name]}.val.map fun row => {mapped})")
  formula = sql_formula(projection, tables, predicates, fields)
  capacity = compact_capacity(tables, predicates, vectors, accessors, db_type_name)
  spec_namespace = f"JoblightCompactRowQ{query}_{implementation.replace('-', '_')}"
  spec = render_sql_spec(query, lean_module, namespace, spec_namespace, db_type_name,
    output_type, records[output_type], projection, tables, formula, fields, [], database, capacity)
  return spec, render_compact_contract(query, lean_module, spec_namespace, db_type_name, entry)


def render_demo_compact_catalog(query, lean_module, sql, source, columns):
  projection, tables, predicates = catalog_query(sql)
  rows, output = demo_compact_schema(projection, tables, predicates, columns)
  entry = "DemoQuery.run"
  records, db_type, output_type = extracted_records(source, entry)
  db_fields = {table: f"alloc.vec.Vec {row_type}" for table, (row_type, _) in rows.items()}
  if db_type != "Db" or records[db_type] != db_fields:
    raise ValueError("the extracted DemoQuery.Db disagrees with the compact loader schema")
  if output_type != "OutputRow" or list(records[output_type].items()) != [(name, "Std.I32") for name in output]:
    raise ValueError("the extracted DemoQuery.OutputRow disagrees with the SQL projection")

  fields, accessors, nullable, database = {}, {}, set(), []
  for table in tables.values():
    row_type, names = rows[table]
    types = [(name, "Std.I32" if name == "id" else "Option Std.I32") for name in names]
    if list(records.get(row_type, {}).items()) != types:
      raise ValueError(f"the extracted {row_type} disagrees with the compact loader schema")
    fields[table] = dict.fromkeys(names, "Std.I32")
    accessors[table] = {name: f".{name}" for name in names}
    optional = [name for name in names if name != "id"]
    nullable.update((table, name) for name in optional)
    if optional:
      bindings = "\n".join(f"        let {name} ← row.{name}" for name in optional)
      values = ", ".join("row.id.val" if name == "id" else f"{name}.val" for name in names)
      database.append(f"    | .{table} => (db.{table}.val.filterMap fun row => do\n{bindings}\n"
                      f"        pure ⟨{values}⟩).toFinset")
    else:
      database.append(f"    | .{table} => (db.{table}.val.map fun row => row.id.val).toFinset")

  db_type_name = "DemoQuery.Db"
  vectors = {table: table for table in rows}
  capacity = demo_join_capacity(tables, predicates, vectors, accessors, db_type_name, nullable)
  spec_namespace = f"JoblightDemoQ{query}"
  spec = render_sql_spec(query, lean_module, "DemoQuery", spec_namespace, db_type_name,
    output_type, records[output_type], projection, tables, sql_formula(projection, tables, predicates, fields),
    fields, [], database, capacity)
  return spec, render_compact_contract(query, lean_module, spec_namespace, db_type_name, entry,
                                       capacity="JoinCapacity")


def render_compact_contract(query, lean_module, spec_namespace, db_type_name, entry, *, capacity="AnswerCapacity"):
  fol = f"q{query}_fol"
  return f"""{COMPACT_CATALOG_HEADER}
import VerifiedBespoke.Correctness
import {lean_module}.Spec

-- Proof solution: {spec_namespace}.q{query}_solution
open Aeneas Aeneas.Std {spec_namespace}
open scoped {spec_namespace}

namespace {spec_namespace}.ProofContract

abbrev ExpectedSolution := CorrectnessSolution {entry} {fol}

def expectedHyp (db : {db_type_name}) : Prop :=
  InputCapacity db ∧ {capacity} db

end {spec_namespace}.ProofContract
"""


def generic_capacity(tables, predicates, positions):
  """Count SQL bag answers for the title-centered JOB-light joins."""
  title = next(alias for alias, name in tables.items() if name == "title")
  leaves = [alias for alias in tables if alias != title]
  expected = {frozenset((f"{title}.id", f"{alias}.movie_id")) for alias in leaves}
  joins = set()
  filters = {alias: [] for alias in tables}
  for left, op, right in predicates:
    alias, column = left.split(".")
    if "." in right:
      if op != "=":
        raise ValueError("generic answer capacity requires equality joins")
      joins.add(frozenset((left, right)))
    else:
      row = "titleRow" if alias == title else "row"
      slot = positions[tables[alias]][column]
      filters[alias].append(f"(intAt cellInt {row}.val {slot}).any (fun value => decide (value {op} ({right})))")
  if joins != expected:
    raise ValueError("generic answer capacity requires joins from title.id to each movie_id")
  products = []
  for alias in leaves:
    table = tables[alias]
    slot = positions[table]["movie_id"]
    conditions = " && ".join([f"(intAt cellInt row.val {slot} == some key)", *filters[alias]])
    products.append(f"(db.{table}.val.filter fun row => {conditions}).length")
  count = " *\n        ".join(products) or "1"
  if filters[title]:
    conditions = " && ".join(filters[title])
    count = f"if {conditions} then\n        {count}\n      else 0"
  return f"""def answerCount (db : DemoQuery.Db) : Nat :=
  (db.title.val.map fun titleRow =>
    match intAt cellInt titleRow.val {positions['title']['id']} with
    | none => 0
    | some key =>
      {count}).sum
"""


def render_generic_catalog(query, lean_module, sql, source, columns):
  projection, tables, predicates = catalog_query(sql)
  if not re.search(r"(?m)^namespace DemoQuery$", source) or not re.search(
      r"(?m)^def run\s+\(\w+\s*:\s*Db\)\s*:\s*Result\s*\(alloc\.vec\.Vec\s*"
      r"\(alloc\.vec\.Vec\s+Cell\)\)\s*:=", source):
    raise ValueError("expected an extracted DemoQuery.run with the generic cell interface")
  db = re.search(r"(?m)^structure Db where\n((?:  \w+ : [^\n]+\n)+)", source)
  expected_fields = {table: "alloc.vec.Vec (alloc.vec.Vec Cell)" for table in tables.values()}
  if not db or dict(re.findall(r"(?m)^  (\w+) : (.+)$", db[1])) != expected_fields:
    raise ValueError("the extracted database fields disagree with the JOB-light SQL tables")
  if set(columns) != set(expected_fields):
    raise ValueError("the loader schema disagrees with the JOB-light SQL tables")

  referenced = referenced_columns(projection, tables, predicates)
  positions, fields = {}, {}
  relation_fields, abstractions, valid_tables = [], [], []
  for table in tables.values():
    positions[table] = {name: index for index, (name, _) in enumerate(columns[table])}
    if len(positions[table]) != len(columns[table]) or any(kind != "INTEGER" for _, kind in columns[table]):
      raise ValueError(f"expected distinct integer columns for {table}")
    if "id" not in positions[table]:
      raise ValueError(f"missing the required {table}.id column")
    fields[table] = {name: "Std.I32" for name in positions[table] if name in referenced[table]}
    attrs = ", ".join(f'⟨"{name}", .integer⟩' for name in fields[table])
    relation_fields.append(f"    | .{table} => [{attrs}]")
    indexes = ", ".join(str(positions[table][name]) for name in fields[table])
    abstractions.append(f"    | .{table} => (db.{table}.val.filterMap fun row => project cellInt row.val [{indexes}]).toFinset")
    valid_tables.append(f"validTable {len(columns[table])} {positions[table]['id']} db.{table}")
  if any(name.rsplit(".", 1)[1] != "id" for name in projection):
    raise ValueError("generic proof setup requires a projection of non-null primary keys")
  if "title" not in positions:
    raise ValueError("generic proof setup requires a title-centered join")
  selected, formula = sql_formula(projection, tables, predicates, fields)
  relations = "\n".join(f"  | {name}" for name in tables.values())
  relation_fields = "\n".join(relation_fields)
  abstractions = "\n".join(abstractions)
  validity = " ∧\n  ".join(valid_tables)
  capacity = generic_capacity(tables, predicates, positions)
  namespace = f"JoblightDemoQ{query}"
  fol = f"q{query}_fol"
  spec = f"""{GENERIC_CATALOG_HEADER}
import VerifiedBespoke.GenericRows
import {lean_module}.Generated

open Aeneas Aeneas.Std VerifiedBespoke.GenericRows

namespace {namespace}

inductive Rel where
{relations}
deriving DecidableEq, Fintype

scoped instance : Schema where
  Rel := Rel
  attrs
{relation_fields}

scoped instance : HasSorts Rel where
  sorts R := Schema.sorts R

def {fol} : Query :=
  {{{{ ({selected}) |
    {formula} }}}}

def cellInt : DemoQuery.Cell → Option Int
  | .Int value => some value.val
  | _ => none

/-- A NULL in a join or filter column cannot satisfy its SQL comparison. -/
instance : DBAbs DemoQuery.Db where
  abs db := Database.mk fun
{abstractions}

def validCell : DemoQuery.Cell → Prop
  | .Null => True
  | .Int value => -(2 ^ 31 : Int) ≤ value.val ∧ value.val < (2 ^ 31 : Int)
  | _ => False

def validTable (width idColumn : Nat) (table : alloc.vec.Vec (alloc.vec.Vec DemoQuery.Cell)) : Prop :=
  table.val.length < Usize.max ∧
    ∀ row ∈ table.val, row.val.length = width ∧
      (∀ cell ∈ row.val, validCell cell) ∧ (intAt cellInt row.val idColumn).isSome = true

def wellFormed (db : DemoQuery.Db) : Prop :=
  {validity}

{capacity}
instance : RecordAbs (DBTuple (sorts {fol})) {fol} where
  abs := id

/-- Accept the actual Rust result only if every row decodes at the SQL projection's arity. -/
def checkedRun (db : DemoQuery.Db) : Result (alloc.vec.Vec (DBTuple (sorts {fol}))) := do
  let rows ← DemoQuery.run db
  decodeOutput cellInt (List.range {len(projection)}) rows

end {namespace}
"""
  contract = f"""{GENERIC_CATALOG_HEADER}
import VerifiedBespoke.Correctness
import {lean_module}.Spec

-- Proof solution: {namespace}.q{query}_solution
open Aeneas Aeneas.Std {namespace}
open scoped {namespace}

namespace {namespace}.ProofContract

abbrev ExpectedSolution := CorrectnessSolution checkedRun {fol}

def expectedHyp (db : DemoQuery.Db) : Prop :=
  wellFormed db ∧ answerCount db ≤ Usize.max

end {namespace}.ProofContract
"""
  return spec, contract
