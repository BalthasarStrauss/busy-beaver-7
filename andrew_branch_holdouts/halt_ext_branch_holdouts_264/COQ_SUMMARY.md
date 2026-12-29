# `halt_ext_branch_holdouts_264.txt` — Coq `8.20.1` Proofs

- **Source list:** `halt_ext_branch_holdouts_264.txt` (Andrew Ducharme, `264` holdouts)
- **Coq-proven total:** **`110`** (**`104`** halt, **`6`** non-halt)
- **Remaining holdouts:** **`154`**
- **Proof shards:** `71` (`75` total `.v` incl. base files) | **`Admitted`: `0`** | **Timed-out/failed:** `0`
- **Max halter:** `1RB0RF_1LC1LB_1RD0LC_1LE0RE_1RA0RB_---1RG_0RD0RE` — **`65,541,391,267,982`** steps (`30,708,282` ops, `p=8`)

## Files

- `halt_104.txt` — plain 48-char TM list of Coq-proven halters
- `halt_steps_104.tsv` — exact `steps`, `ops`, `p`, `halt_at`, `undef_count` (sorted desc by `steps`)
- `nonhalt_6.txt` — plain 48-char TM list of Coq-proven non-halters
- `remaining_holdouts_154.txt` — remaining undecided holdouts
- `coq/` — Coq `8.20.1` proof files (`SHA256SUMS` verified)

## Proof Families

| Family | Coq-Proven Lemmas |
| :--- | ---: |
| `BSIM7` | `105` |
| `CTL7D` | `4` |
| `RRBA7` | `1` |
