# `halters_branch_holdouts_120.txt` — Coq `8.20.1` Proofs

- **Source list:** `halters_branch_holdouts_120.txt` (Andrew Ducharme, `120` holdouts)
- **Coq-proven total:** **`17`** (**`15`** halt, **`2`** non-halt)
- **Remaining holdouts:** **`103`**
- **Proof shards:** `11` (`14` total `.v` incl. base files) | **`Admitted`: `0`** | **Timed-out/failed:** `0`
- **Max halter:** `1RB1RD_0RC---_1RD1RA_1RE1LG_1LF0RG_0LA0LF_1RD0RF` — **`1,014,813,609,433,485`** steps (`122,031,493` ops, `p=12`)

## Files

- `halt_15.txt` — plain 48-char TM list of Coq-proven halters
- `halt_steps_15.tsv` — exact `steps`, `ops`, `p`, `halt_at`, `undef_count` (sorted desc by `steps`)
- `nonhalt_2.txt` — plain 48-char TM list of Coq-proven non-halters
- `remaining_holdouts_103.txt` — remaining undecided holdouts
- `coq/` — Coq `8.20.1` proof files (`SHA256SUMS` verified)

## Proof Families

| Family | Coq-Proven Lemmas |
| :--- | ---: |
| `BSIM7` | `16` |
| `CTL7D` | `1` |
