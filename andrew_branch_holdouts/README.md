# Andrew Ducharme's 4 BB(7) Branch Holdout Lists — Coq `8.20.1` Proofs

All four lists are stored isolated from the main baseline (`coq/`) and every proof is formally verified in Coq `8.20.1` (`0` `Admitted`, `0` timed-out/failed).

Direct uncompressed `.txt` lists and `steps`/`ops`/`p` TSVs without cloning: https://drive.google.com/drive/folders/1jf1T1AIXcI-z19v7RQMMZvc3_4ElkRi7

| List | Input | Coq-Proven | Halt | Non-Halt | Remaining | Max Halter Steps |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`7x2_branch_holdouts_35309`](7x2_branch_holdouts_35309/COQ_SUMMARY.md) | `35,309` | **`10,706`** | `9,519` | `1,187` | `24,603` | `49,793,654,701,818,067` |
| [`halters_branch_holdouts_120`](halters_branch_holdouts_120/COQ_SUMMARY.md) | `120` | **`17`** | `15` | `2` | `103` | `1,014,813,609,433,485` |
| [`halt_ext_branch_holdouts_264`](halt_ext_branch_holdouts_264/COQ_SUMMARY.md) | `264` | **`110`** | `104` | `6` | `154` | `65,541,391,267,982` |
| [`halters_branch_gen2_partial_holdouts_221`](halters_branch_gen2_partial_holdouts_221/COQ_SUMMARY.md) | `221` | **`208`** | `207` | `1` | `13` | `209,146,264,241,497,177` |
| **Total** | **`35,914`** | **`11,041`** | **`9,845`** | **`1,196`** | **`24,873`** | **`209,146,264,241,497,177`** |

## File Naming (per list folder)

- `halt_<N>.txt` — plain 48-char TM list of Coq-proven halters
- `halt_steps_<N>.tsv` — exact `steps`, `ops`, `p`, `halt_at`, `undef_count` (tab-separated, sorted descending by `steps`)
- `nonhalt_<N>.txt` — plain 48-char TM list of Coq-proven non-halters
- `remaining_holdouts_<N>.txt` — remaining undecided holdouts
- `coq/` — Coq `8.20.1` proof shards + base files + `SHA256SUMS`
- `COQ_SUMMARY.md` — family breakdown and max halter stats

## Highlight

- Longest halter across all 4 lists (in `halters_branch_gen2_partial_holdouts_221/`):
  `1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA0RE_1RE---` — **`209,146,264,241,497,177`** steps (`1,965,628,410` ops, `p=12`, `0`-axiom `BSIM7` proof).

## Clone Only These 4 Lists (Sparse Checkout)

```bash
git clone --depth 1 --filter=blob:none --sparse https://github.com/BalthasarStrauss/busy-beaver-7.git
cd busy-beaver-7
git sparse-checkout set andrew_branch_holdouts
```

## Verify

```bash
cd andrew_branch_holdouts
./verify_andrew_coq.sh --sample                               # fast smoke check (all 4 lists)
./verify_andrew_coq.sh --list halters_branch_holdouts_120     # verify 1 list in full
./verify_andrew_coq.sh                                        # full check (all 4 lists)
```
