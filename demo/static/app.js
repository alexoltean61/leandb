"use strict";

const byId = (id) => document.getElementById(id);
const benchmark = byId("benchmark");
const querySelect = byId("query");
const participant = byId("participant");
const dialog = byId("artifact");
const state = { catalog: [], budget: null, scope: 0, actionSerial: 0, session: null, openFile: null, loading: false, pendingAction: false };
const timeFormat = new Intl.NumberFormat(undefined, { minimumFractionDigits: 1, maximumFractionDigits: 1 });
const budgetFormat = new Intl.NumberFormat(undefined, { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const ms = (value) => `${timeFormat.format(value)} ms`;

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text !== undefined) node.textContent = text;
  if (className) node.className = className;
  return node;
}

async function call(path, payload) {
  const init = payload instanceof Blob ? {
    method: "POST",
    headers: { "Content-Type": "text/plain; charset=utf-8" },
    body: payload,
  } : payload ? {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(payload),
  } : {};
  const response = await fetch(path, { ...init, cache: "no-store" });
  const data = await response.json();
  if (!response.ok) throw Object.assign(new Error(data.error), { status: response.status });
  return data;
}

function showError(message = "") {
  const error = byId("error");
  error.textContent = message;
  error.hidden = !message;
}

function currentQuery() {
  return state.catalog.find((q) => q.benchmark === benchmark.value && q.number === Number(querySelect.value));
}

function formatSql(query) {
  const clauses = /^SELECT\s+([\w.,\s]+?)\s+FROM\s+([\w.,\s]+?)\s+WHERE\s+([\s\S]+)$/i.exec(query.sql);
  if (!clauses) return query.sql;
  const [, columns, tables, where] = clauses;
  const list = (text) => text.trim().replace(/\s*,\s*/g, ", ").replace(/\s+/g, " ");
  const predicates = query.benchmark === "joblight" ? where.replace(/ +AND +/g, "\n  AND ") : where;
  return `SELECT ${list(columns)}\nFROM ${list(tables)}\nWHERE ${predicates}`;
}

function renderSql(query) {
  const keywords = /('(?:[^']|'')*'|\b\d+(?:\.\d+)?\b|\b(?:select|from|where|and|or|as|with|count|sum|avg|min|max|cast|case|when|then|else|end|order|group|limit|by|having|desc|asc|join|on|exists|not|in|between|is|null|date|interval|like|distinct)\b)/gi;
  const lines = formatSql(query).split("\n").map((text) => {
    const line = element("span", undefined, "line");
    text.split(keywords).forEach((token, index) => {
      if (index % 2 === 0) line.append(document.createTextNode(token));
      else line.append(element("span", token, token[0] === "'" ? "string" : /^\d/.test(token) ? "number" : "keyword"));
    });
    return line;
  });
  byId("sql").replaceChildren(...lines);
}

function renderChart(session) {
  const best = session?.leaderboard[0];
  const rows = [
    ["DuckDB", session?.baseline, "duck"],
    ["Rust (before)", session?.previous, "previous"],
    ["Rust (after)", session?.current, "current"],
    ["Best overall", best?.milliseconds, "best"],
  ];
  const max = Math.max(0, ...rows.map(([, value]) => value ?? 0));
  const chart = byId("chart");
  chart.setAttribute("aria-label", rows.map(([label, value]) => `${label}: ${value == null ? "pending" : ms(value)}`).join(", "));
  chart.replaceChildren(...rows.map(([name, value, kind]) => {
    const row = element("div", undefined, "bar-row");
    const track = element("div", undefined, "bar-track");
    if (value != null) {
      const bar = element("div", undefined, `bar ${kind}`);
      bar.style.width = `${Math.min(100, Math.max(.5, 100 * value / max))}%`;
      track.append(bar);
    }
    const label = element("span", name, "bar-label");
    if (kind === "duck") {
      const icon = element("img");
      icon.src = "/icons/duckdb-icon.png";
      icon.alt = "";
      icon.width = icon.height = 16;
      label.prepend(icon);
    }
    row.append(label, track, element("span", value == null ? "—" : ms(value), "bar-value"));
    return row;
  }));
  const previous = session?.previous;
  const current = session?.current;
  const comparison = previous && current
    ? (previous >= current ? `${(previous / current).toFixed(2)}× faster than before`
      : `${(current / previous).toFixed(2)}× slower than before`)
    : "";
  byId("comparison").textContent = comparison;
  byId("comparison").hidden = !comparison;
}

function renderMessages(messages) {
  const container = byId("messages");
  const signature = JSON.stringify(messages);
  if (container.dataset.rendered === signature) return;
  container.dataset.rendered = signature;
  const list = messages.length ? messages : [
    { role: "system", text: "Ask about this query or request a Rust implementation." },
  ];
  container.replaceChildren(...list.map(({ role, text }) => element("div", text, `message ${role}`)));
  container.scrollTop = container.scrollHeight;
}

function rustChanges(session) {
  if (session.repairReady) return ["Proposed repair", session.repairDiff];
  if (session.repairDiff) return ["Failed repair", session.repairDiff];
  return ["Rust revision", session.diff];
}

function renderRustFile(session, blocked) {
  const name = session?.files.find((file) => file.endsWith(".rs"));
  byId("chat-files").hidden = !name;
  if (!name) return;
  byId("chat-rust-name").textContent = name;
  const [title, diff] = rustChanges(session);
  const changes = byId("rust-changes");
  changes.hidden = !diff;
  changes.disabled = blocked;
  if (!diff) return;
  let added = 0;
  let removed = 0;
  for (const [index, line] of diff.split("\n").entries()) {
    const kind = diffLineKind(line, index);
    if (kind === "add") added++;
    if (kind === "remove") removed++;
  }
  byId("lines-added").textContent = `+${added.toLocaleString()}`;
  byId("lines-removed").textContent = `−${removed.toLocaleString()}`;
  changes.title = `View ${title.toLowerCase()} diff`;
  changes.setAttribute("aria-label", `${title} diff, ${added} lines added, ${removed} lines removed`);
}

function status(id, text, kind) {
  const node = byId(id);
  node.textContent = text;
  node.className = kind ? `status ${kind}` : "status";
}

function selectVerificationTab(active) {
  for (const tab of byId("verification-tabs").querySelectorAll('[role="tab"]')) {
    const selected = tab === active;
    tab.setAttribute("aria-selected", String(selected));
    tab.tabIndex = selected ? 0 : -1;
    byId(tab.getAttribute("aria-controls")).hidden = !selected;
  }
}

function renderVerification(session, blocked) {
  const extraction = session?.extraction;
  const proof = session?.proof;
  const result = session?.resultCheck;
  const available = session?.proofAvailable;
  const prepared = session?.proofPrepared;
  const checking = session?.busy === "extract";
  const comparing = session?.busy === "check-result";
  const preparing = session?.busy === "prepare-proof";
  status("extract-status", checking && extraction !== "passed" ? "Running" : extraction === "passed" ? "✅ Pass"
    : extraction === "failed" ? "Failed" : session?.current == null ? "Waiting for Rust" : "Unchecked",
  extraction === "passed" ? "good" : !checking && extraction === "failed" ? "bad" : "");
  byId("result-label").textContent = session?.repairReady ? "Sorted rows for proposed repair" : "Sorted projected rows";
  status("result-status", comparing ? "Running" : result === "matched" ? "✅ Match" : result === "mismatch" ? "Mismatch"
    : result === "error" ? "Check failed" : "Unchecked",
  comparing ? "" : result === "matched" ? "good" : result === "mismatch" || result === "error" ? "bad" : "");
  byId("check-result").disabled = blocked || !session?.resultCheckAvailable;
  byId("check-result").textContent = comparing ? "Checking DuckDB result…" : "Check DuckDB result";
  byId("aeneas-tab-check").hidden = extraction !== "passed";
  byId("duckdb-tab-check").hidden = comparing || result !== "matched";
  byId("proof-tab-check").hidden = proof !== "verified";
  byId("proof-tab").classList.toggle("has-counterexample", proof === "counterexample");
  status("proof-status", available === false ? "Unavailable" : proof === "verified" ? "✅ Verified" : proof === "running" ? "Running"
    : proof === "counterexample" ? "Counterexample" : proof === "failed" ? "Failed" : "Unproved",
  proof === "running" ? "running" : proof === "verified" ? "good" :
    proof === "failed" || proof === "counterexample" ? "bad" : "");
  const imported = Boolean(session?.rustImported);
  byId("choose-rust").hidden = imported;
  byId("choose-rust").disabled = blocked || imported;
  byId("extract").disabled = blocked || session?.current == null;
  byId("extract").hidden = extraction === "passed" && !checking;
  byId("extract").textContent = checking ? "Checking extraction…" : "Check extraction";
  byId("repair").hidden = checking || extraction !== "failed" || Boolean(session?.repairReady);
  byId("repair").disabled = blocked || Boolean(state.budget?.exhausted);
  const reviewRepair = byId("review-repair");
  reviewRepair.hidden = !(session?.repairReady || session?.repairDiff);
  reviewRepair.disabled = blocked;
  reviewRepair.textContent = session?.repairReady ? "Check proposed repair" : "View failed repair";
  byId("apply").disabled = blocked || !session?.repairReady;
  byId("prepare-proof").hidden = !available || prepared;
  byId("prepare-proof").disabled = blocked || extraction !== "passed";
  byId("prepare-proof").textContent = preparing ? "Preparing proof inputs…" : "Prepare proof inputs";
  byId("prove").hidden = !prepared;
  byId("prove").disabled = blocked || Boolean(state.budget?.exhausted) || !available || !prepared
    || extraction !== "passed" || proof === "verified";
  byId("proof-note").textContent = available === false
    ? "The demo supports Lean proof setup for JOB-light."
    : "";
  renderProofFiles(session);
}

function proofChevron() {
  const arrow = element("span", undefined, "file-arrow");
  arrow.setAttribute("aria-hidden", "true");
  return arrow;
}

function proofFileRow(name, label = name) {
  const item = element("li");
  const button = element("button", label, name === "Counterexample.lean" ? "quiet counterexample-file" : "quiet");
  button.type = "button";
  button.setAttribute("aria-haspopup", "dialog");
  button.append(proofChevron());
  if (name === "Correctness.lean" || name.startsWith("Auxs/")) {
    const count = element("span", undefined, "proof-line-count muted");
    count.dataset.fileName = name;
    count.hidden = true;
    button.append(count);
  }
  button.addEventListener("click", () => openFile(name).catch((error) => showError(error.message)));
  item.append(button);
  return item;
}

function renderSingleFile(id, name = "") {
  const list = byId(id);
  if (list.dataset.rendered === name) return;
  list.dataset.rendered = name;
  list.replaceChildren(...(name ? [proofFileRow(name)] : []));
}

function renderProofFiles(session) {
  const files = byId("files");
  const all = session?.files ?? [];
  const rust = all.find((name) => name.endsWith(".rs"));
  const generated = all.find((name) => name === "Generated.lean");
  renderSingleFile("extraction-files", generated);
  const names = all.filter((name) => name !== rust && name !== generated);
  const auxPrefix = "Auxs/";
  const helpers = names.filter((name) => name.startsWith(auxPrefix));
  const showAuxs = session?.benchmark === "joblight" && (Boolean(session.proofPrepared) || helpers.length > 0);
  const signature = JSON.stringify([names, showAuxs]);
  if (files.dataset.rendered !== signature) {
    const [previousNames] = JSON.parse(files.dataset.rendered ?? "[[]]");
    files.dataset.rendered = signature;
    const rows = names.filter((name) => !showAuxs || !name.startsWith(auxPrefix)).map((name) => proofFileRow(name));
    if (showAuxs) {
      const item = element("li");
      const folder = element("details", undefined, "proof-aux");
      const wasOpen = files.querySelector(".proof-aux")?.open ?? true;
      folder.open = wasOpen || helpers.some((name) => !previousNames.includes(name));
      const summary = element("summary", auxPrefix);
      summary.append(proofChevron());
      const list = element("ul");
      list.append(...helpers.map((name) => proofFileRow(name, name.slice(auxPrefix.length))));
      folder.append(summary, list);
      item.append(folder);
      rows.push(item);
    }
    files.replaceChildren(...rows);
  }
  const lineCounts = session?.proofFileLines ?? { "Correctness.lean": session?.correctnessLines };
  for (const count of files.querySelectorAll(".proof-line-count")) {
    const lines = lineCounts[count.dataset.fileName];
    count.hidden = lines == null;
    const text = lines == null ? "" : `${lines.toLocaleString()} ${lines === 1 ? "line" : "lines"}`;
    if (count.textContent !== text) count.textContent = text;
  }
}

function renderLeaderboard(rows) {
  const leaders = byId("leaders");
  const signature = JSON.stringify(rows);
  if (leaders.dataset.rendered === signature) return;
  leaders.dataset.rendered = signature;
  const scrollTop = leaders.scrollTop;
  leaders.replaceChildren(...(rows.length ? rows.map((entry, index) => {
    const row = element("li");
    const name = element("span", entry.name + (entry.proved ? " ✓" : ""), "leader-name");
    name.title = name.textContent;
    row.append(element("span", String(index + 1), "rank"),
      name,
      element("span", ms(entry.milliseconds), "leader-time"));
    return row;
  }) : [element("li", "No verified Rust timings yet.", "muted")]));
  leaders.scrollTop = scrollTop;
}

function renderBudget(budget) {
  if (!budget) return;
  const label = byId("model-budget");
  label.hidden = false;
  label.classList.toggle("exhausted", budget.exhausted);
  label.textContent = `${budgetFormat.format(budget.remaining)}$/${budgetFormat.format(budget.limit)}$ left`;
  label.title = `${budgetFormat.format(budget.spent)}$ estimated model spend in this session`;
}

function renderEffortOptions(efforts) {
  const select = byId("chat-effort");
  const signature = JSON.stringify(efforts);
  if (select.dataset.rendered === signature) return;
  select.dataset.rendered = signature;
  select.replaceChildren(...efforts.map((level, index) => new Option(
    `${"•".repeat(index + 1)} ${level}`, level)));
}

function render() {
  const session = state.session;
  if (session?.budget) state.budget = session.budget;
  renderBudget(state.budget);
  const blocked = state.loading || state.pendingAction || !session || Boolean(session.busy);
  if (session?.efforts) renderEffortOptions(session.efforts);
  for (const setting of ["model", "effort"]) {
    const select = byId(`chat-${setting}`);
    if (session?.[setting] && select.value !== session[setting]) select.value = session[setting];
    select.disabled = blocked || select.options.length < 2;
  }
  byId("send").disabled = blocked || Boolean(state.budget?.exhausted) || !byId("prompt").value.trim();
  byId("send").hidden = ["optimize", "repair", "import-rust"].includes(session?.busy);
  byId("stop").hidden = !byId("send").hidden;
  byId("stop").disabled = state.pendingAction || !session?.canStop;
  byId("new-session").disabled = state.loading;
  const stage = byId("stage");
  stage.textContent = state.loading ? "Opening query…" : session?.stage ?? "";
  stage.hidden = !stage.textContent;
  renderChart(session);
  renderRustFile(session, blocked);
  renderMessages(session?.messages ?? []);
  renderVerification(session, blocked);
  renderLeaderboard(session?.leaderboard ?? []);
}

function populateQueries(preferred) {
  const list = state.catalog.filter((q) => q.benchmark === benchmark.value);
  querySelect.replaceChildren(...list.map((q) => new Option(`Q${q.number}`, String(q.number))));
  if (list.some((q) => q.number === preferred)) querySelect.value = String(preferred);
}

async function selectQuery(fresh = false) {
  const query = currentQuery();
  if (!query) return;
  const scope = ++state.scope;
  state.loading = true;
  state.pendingAction = false;
  state.session = null;
  state.openFile = null;
  if (dialog.open) dialog.close();
  showError();
  selectVerificationTab(byId("aeneas-tab"));
  renderSql(query);
  byId("leaderboard-query").textContent = `${benchmark.selectedOptions[0].text} Q${query.number}`;
  render();
  const cacheKey = `demo.session.${query.benchmark}.${query.number}`;
  localStorage.setItem("demo.selection", JSON.stringify([query.benchmark, query.number]));
  localStorage.setItem("demo.participant", participant.value);
  try {
    const id = !fresh && localStorage.getItem(cacheKey);
    let session;
    if (id) {
      try { session = await call(`/api/sessions/${id}`); }
      catch (error) { if (error.status !== 404) throw error; }
    }
    if (!session) {
      session = await call("/api/sessions", { benchmark: query.benchmark, query: query.number, name: participant.value });
    }
    if (scope === state.scope) {
      localStorage.setItem(cacheKey, session.id);
      state.session = session;
    }
  } catch (error) {
    if (scope === state.scope) showError(error.message);
  } finally {
    if (scope === state.scope) {
      state.loading = false;
      render();
    }
  }
}

function highlightLean(source) {
  const tokens = /(?<comment>--[^\n]*|\/-)|(?<string>"(?:\\.|[^"\\])*")|(?<keyword>\b(?:abbrev|axiom|by|class|def|deriving|do|else|end|example|false|fun|have|if|import|inductive|instance|let|match|mutual|namespace|opaque|open|private|return|scoped|set_option|structure|then|theorem|true|universe|variable|where|with)\b)|(?<number>\b\d[\d_]*(?:#[a-z]\w*)?\b)|(?<symbol>:=|=>|->|←|→|↔|∀|∃|∧|∨|¬|×|≤|≥|≠|⟨|⟩)/g;
  const delimiters = /\/-|-\//g;
  const result = document.createDocumentFragment();
  let offset = 0;
  for (let match; (match = tokens.exec(source));) {
    if (match[0] === "/-") {
      delimiters.lastIndex = tokens.lastIndex;
      let depth = 1;
      let delimiter;
      while (depth && (delimiter = delimiters.exec(source))) {
        depth += delimiter[0] === "/-" ? 1 : -1;
      }
      tokens.lastIndex = depth ? source.length : delimiters.lastIndex;
    }
    const kind = Object.keys(match.groups).find((name) => match.groups[name] !== undefined);
    result.append(document.createTextNode(source.slice(offset, match.index)),
      element("span", source.slice(match.index, tokens.lastIndex), "lean-" + kind));
    offset = tokens.lastIndex;
  }
  result.append(document.createTextNode(source.slice(offset)));
  return result;
}

function diffLineKind(line, index) {
  if (index < 2) return "";
  if (line.startsWith("+")) return "add";
  if (line.startsWith("-")) return "remove";
  return line.startsWith("@@") ? "hunk" : "";
}

function paintArtifact(title, source, {diff = false, repair = false} = {}) {
  byId("artifact-title").textContent = title;
  byId("apply").hidden = !repair;
  const body = byId("artifact-body");
  const top = body.scrollTop;
  const lean = !diff && title.endsWith(".lean");
  body.classList.toggle("lean-source", lean);
  if (lean) {
    body.replaceChildren(highlightLean(source));
  } else {
    const lines = document.createDocumentFragment();
    for (const [index, line] of source.split("\n").entries()) {
      lines.append(element("span", line || " ", diff ? diffLineKind(line, index) : ""));
    }
    body.replaceChildren(lines);
  }
  body.scrollTop = top;
  if (!dialog.open) dialog.showModal();
}

async function openFile(name) {
  const id = state.session?.id;
  if (!id) return;
  const file = await call(`/api/sessions/${id}/file?name=${encodeURIComponent(name)}`);
  if (id !== state.session?.id) return;
  state.openFile = name;
  paintArtifact(file.name, file.text + (file.truncated ? "\n… file preview truncated" : ""));
}

async function action(name, prompt = "") {
  const id = state.session?.id;
  if (!id || state.pendingAction || (name === "stop" ? !state.session.canStop : state.session.busy)) return false;
  state.actionSerial += 1;
  state.pendingAction = true;
  render();
  showError();
  try {
    const url = `/api/sessions/${id}`;
    const received = name === "import-rust" ? await call(`${url}/rust`, prompt)
      : await call(`${url}/actions`, { action: name, prompt });
    if (id === state.session?.id) state.session = received;
    return id === state.session?.id;
  } catch (error) {
    if (id === state.session?.id) {
      if (error.status === 404) await selectQuery(true);
      else showError(error.message);
    }
    return false;
  } finally {
    if (id === state.session?.id) {
      state.pendingAction = false;
      render();
    }
  }
}

function importRust(files) {
  if (byId("choose-rust").disabled) return;
  const file = files[0];
  if (files.length !== 1 || !/\.rs$/i.test(file.name) || !file.size || file.size > 256 * 1024) {
    showError("Choose one nonempty .rs file of at most 256 KiB.");
    return;
  }
  action("import-rust", file);
}

async function poll() {
  const id = state.session?.id;
  const serial = state.actionSerial;
  if (id && !state.pendingAction) {
    try {
      const received = await call(`/api/sessions/${id}`);
      if (id === state.session?.id && serial === state.actionSerial && !state.pendingAction) {
        state.session = received;
        render();
        if (dialog.open && state.openFile?.endsWith(".lean") && received.busy === "prove") await openFile(state.openFile);
      }
    } catch (error) {
      if (id === state.session?.id && serial === state.actionSerial && !state.pendingAction) {
        if (error.status === 404) await selectQuery(true);
        else showError(error.message);
      }
    }
  }
  setTimeout(poll, 1350);
}

benchmark.addEventListener("change", () => {
  populateQueries(benchmark.value === "joblight" ? 46 : 6);
  selectQuery();
});
querySelect.addEventListener("change", () => selectQuery());
byId("new-session").addEventListener("click", () => selectQuery(true));
for (const setting of ["model", "effort"]) {
  byId(`chat-${setting}`).addEventListener("change", (event) => action(`set-${setting}`, event.target.value));
}
byId("stop").addEventListener("click", () => action("stop"));
const rustUpload = byId("rust-upload");
const rustImport = byId("rust-import");
byId("choose-rust").addEventListener("click", () => rustUpload.click());
rustUpload.addEventListener("change", () => {
  if (rustUpload.files.length) importRust(rustUpload.files);
  rustUpload.value = "";
});
rustImport.addEventListener("dragover", (event) => {
  event.preventDefault();
  const ready = !byId("choose-rust").disabled;
  event.dataTransfer.dropEffect = ready ? "copy" : "none";
  rustImport.classList.toggle("dragging", ready);
});
rustImport.addEventListener("dragleave", (event) => {
  if (!rustImport.contains(event.relatedTarget)) rustImport.classList.remove("dragging");
});
rustImport.addEventListener("drop", (event) => {
  event.preventDefault();
  rustImport.classList.remove("dragging");
  importRust(event.dataTransfer.files);
});
for (const tab of byId("verification-tabs").querySelectorAll('[role="tab"]')) {
  tab.addEventListener("click", () => selectVerificationTab(tab));
  tab.addEventListener("keydown", (event) => {
    const tabs = [...byId("verification-tabs").querySelectorAll('[role="tab"]')];
    const index = tabs.indexOf(tab);
    const next = { ArrowLeft: (index + tabs.length - 1) % tabs.length,
      ArrowRight: (index + 1) % tabs.length, Home: 0, End: tabs.length - 1 }[event.key];
    if (next === undefined) return;
    event.preventDefault();
    selectVerificationTab(tabs[next]);
    tabs[next].focus();
  });
}
byId("prompt").addEventListener("input", () => {
  byId("send").disabled = !byId("prompt").value.trim() || !state.session || Boolean(state.session.busy)
    || state.pendingAction || Boolean(state.budget?.exhausted);
});
byId("prompt").addEventListener("keydown", (event) => {
  if (event.key !== "Enter" || event.shiftKey || event.isComposing) return;
  event.preventDefault();
  const send = byId("send");
  if (!event.repeat && !send.disabled) byId("chat").requestSubmit(send);
});
byId("chat").addEventListener("submit", async (event) => {
  event.preventDefault();
  const input = byId("prompt");
  const value = input.value.trim();
  if (value && await action("optimize", value) && input.value.trim() === value) {
    input.value = "";
    render();
  }
});
["extract", "repair", "check-result", "prepare-proof", "prove"].forEach((id) => byId(id).addEventListener("click", () => action(id)));
function openRustDiff() {
  const session = state.session;
  if (!session) return;
  const [title, diff] = rustChanges(session);
  state.openFile = null;
  paintArtifact(title, diff ?? "", {diff: true, repair: session.repairReady});
}
byId("review-repair").addEventListener("click", openRustDiff);
byId("rust-changes").addEventListener("click", openRustDiff);
byId("apply").addEventListener("click", () => {
  dialog.close();
  action("apply");
});
byId("chat-rust-file").addEventListener("click", () => {
  openFile(byId("chat-rust-name").textContent).catch((error) => showError(error.message));
});
dialog.addEventListener("close", () => { state.openFile = null; });

(async function init() {
  try {
    const { queries, budget, model = budget?.model, effort = "medium",
      models = model ? [model] : [], efforts = [effort] } = await call("/api/catalog");
    state.catalog = queries;
    state.budget = budget;
    byId("chat-model").replaceChildren(...models.map((name) => new Option(name, name)));
    renderEffortOptions(efforts);
    byId("chat-model").value = model;
    byId("chat-effort").value = effort;
    renderBudget(budget);
    participant.value = localStorage.getItem("demo.participant") || "";
    const [selected, number] = JSON.parse(localStorage.getItem("demo.selection") || '["joblight",46]');
    benchmark.value = selected;
    populateQueries(number);
    await selectQuery();
    poll();
  } catch (error) { showError(error.message); }
})();
