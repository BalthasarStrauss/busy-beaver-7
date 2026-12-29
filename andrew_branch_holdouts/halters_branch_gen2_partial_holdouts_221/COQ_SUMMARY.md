# `halters_branch_gen2_partial_holdouts_221.txt` — Coq `8.20.1` Proofs

- **Source list:** `halters_branch_gen2_partial_holdouts_221.txt` (Andrew Ducharme, `221` holdouts)
- **Coq-proven total:** **`208`** (**`207`** halt, **`1`** non-halt)
- **Remaining holdouts:** **`13`**
- **Proof shards:** `66` (`67` total `.v` incl. base files) | **`Admitted`: `0`** | **Timed-out/failed:** `0`
- **Max halter:** `1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA0RE_1RE---` — **`209,146,264,241,497,177`** steps (`1,965,628,410` ops, `p=12`)

## Files

- `halt_207.txt` — plain 48-char TM list of Coq-proven halters
- `halt_steps_207.tsv` — exact `steps`, `ops`, `p`, `halt_at`, `undef_count` (sorted desc by `steps`)
- `nonhalt_1.txt` — plain 48-char TM list of Coq-proven non-halters
- `remaining_holdouts_13.txt` — remaining undecided holdouts
- `coq/` — Coq `8.20.1` proof files (`SHA256SUMS` verified)

## Proof Families

| Family | Coq-Proven Lemmas |
| :--- | ---: |
| `BSIM7` | `208` |
