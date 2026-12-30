I want to have a demo for SIGMOD'27.

Now, since I can only run on the server, we need to host here and then on my laptop to access it (send commands etc.)

So I'd like to have sth like this:

1. We select a benchmark JOBlight / TPC-H.

2. Then also a query.

Then we have an input SQL (nice pls) --> see here one: https://github.com/utndatasystems/virtual-demo which shows the selected query.

3. Then we show the DuckDB time (wtih duckdb time as well) --> in a bar plot.

3. Then we haev like a chat where we communicate with an Azure Sol 6.2:

```
(
  read -rsp 'Azure AI Foundry API key: ' FOUNDRY_API_KEY || exit 1
  printf '\n'
  export FOUNDRY_API_KEY

  codex --model gpt-6.2-sol --sandbox workspace-write \
    -c 'model_provider="foundry"' \
    -c 'model_providers.foundry.name="Azure AI Foundry"' \
    -c 'model_providers.foundry.base_url="https://data-systems-codex.services.ai.azure.com/openai/v1"' \
    -c 'model_providers.foundry.env_key="FOUNDRY_API_KEY"' \
    -c 'model_providers.foundry.wire_api="responses"' \
    -c 'model_providers.foundry.supports_websockets=false'
)
```

Which propmts to implement a Rust implemtantin (always Rust).

Like all the baselines we did for JOBlight.

So it assumes in-memory.

Then the user can communicate with the chat to optime the implementation.

After the agent finish --> it shows in the barplot the old <-> new query execution time.

Ok then it can go -> and go ->

5. Then we also show the best eprforming query so far from the all uers.
Since we want to have a leaderbaord per query.

5. Then there's a button to check whether's it's Aeneas extreabable.

--> if it's --> check with green emoji.
--> if not --> say "check whther repairable" --> this starts an agent which test this -- >runs Aeneas etc. --> and returns what's the stuff --> also in the chat --> it proposes what to chance --> we should also show the git diff you know --> with green / red like Codex does lol.

6. Ok --> once the Aneeas goes through we wnt to prove.

So we have a proof button -- >clear???

For this, we'll open a right panel on the right which shows the folder with the contract / specification etc. --> we can click and the popup shows them --> we can also see live the `Auxs` files. Clear???

====

Do everygthing in `demo`.

Clear?

# Agents Notes (Important)

Use DuckDB as the SQL timing baseline. After the Aeneas extraction and Lean
checks pass, the user can trigger a comparison of the sorted projected ID
rows against DuckDB, retaining duplicate rows.
Report the result comparison, extraction, and formal proof separately from
timings. Publish leaderboard timings only after the corresponding Rust
revision's Lean correctness proof passes.
