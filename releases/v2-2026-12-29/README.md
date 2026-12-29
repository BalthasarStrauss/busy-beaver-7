# BB(7) Main Baseline Release `v2-main-2026-12-29`

Delta relative to `v1-2026-12-27` (`d7d18606`, `252,203` Coq `8.20.1` proofs):

| Metric | `v1-2026-12-27` | Delta (`v2 - v1`) | Total (`v2`) |
| :--- | ---: | ---: | ---: |
| Non-halt | `239,122` | `+145,623` | `384,745` |
| Halt | `12,991` | `+3,986` | `16,977` |
| Extra (`halt_accel`/`gpulin34`/`offshoot`) | `90` | `+0` | `90` |
| **Total Coq `8.20.1` proofs** | **`252,203`** | **`+149,609`** | **`401,812`** |

## Files

- `main_new_nonhalt_145623.txt` — plain 48-char TM list of new non-halters since `v1-2026-12-27`.
- `main_new_halt_3986.txt` — plain 48-char TM list of new halters since `v1-2026-12-27`.
- `main_new_halt_steps_3986.tsv` — exact `steps`, `ops`, and block size `p` for all `3,986` new halters (sorted desc by `steps`).
- `main_all_halt_steps_16977.tsv` — exact `steps`, `ops`, and block size `p` for all `16,977` main-baseline halters (sorted desc by `steps`).

## Top Halters

- **New in v2:** `1RB---_1LC0RA_1RG0LD_1LE1LC_1RF1RE_0RG1RB_1LB1RF` — **`1,055,531,171,055,011`** steps (`39,879,180` ops, `p=12`).
- **Overall main baseline:** `1RB1LB_1LC1RF_---0LD_0LE1LF_1RA0RG_1LA0RE_1LF0LA` — **`5,066,551,510,193,488`** steps (`94,371,982` ops, `p=12`).

## Inspect New Shards vs `v1-2026-12-27`

```bash
git diff --name-only --diff-filter=A v1-2026-12-27 v2-main-2026-12-29 -- 'coq/*.v'
```
