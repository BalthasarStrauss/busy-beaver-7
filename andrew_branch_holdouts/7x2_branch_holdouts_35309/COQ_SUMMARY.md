# `7x2_branch_holdouts_35309.txt` — Coq `8.20.1` Proofs

- **Source list:** `7x2_branch_holdouts_35309.txt` (Andrew Ducharme, `35,309` holdouts)
- **Coq-proven total:** **`10,706`** (**`9,519`** halt, **`1,187`** non-halt)
- **Remaining holdouts:** **`24,603`**
- **Proof shards:** `8,028` (`8,034` total `.v` incl. base files) | **`Admitted`: `0`** | **Timed-out/failed:** `0`
- **Max halter:** `1RB0LE_1LC0RF_---0LD_1LE0LG_1LA0RE_1LB0RE_0RE0LF` — **`49,793,654,701,818,067`** steps (`900,039,341` ops, `p=10`)

## Files

- `halt_9519.txt` — plain 48-char TM list of Coq-proven halters
- `halt_steps_9519.tsv` — exact `steps`, `ops`, `p`, `halt_at`, `undef_count` (sorted desc by `steps`)
- `nonhalt_1187.txt` — plain 48-char TM list of Coq-proven non-halters
- `remaining_holdouts_24603.txt` — remaining undecided holdouts
- `coq/` — Coq `8.20.1` proof files (`SHA256SUMS` verified)

## Proof Families

| Family | Coq-Proven Lemmas |
| :--- | ---: |
| `BSIM7` | `9,825` |
| `CTL7D` | `504` |
| `FAR7X` | `157` |
| `FAR7` | `36` |
| `RRBA7` | `184` |
