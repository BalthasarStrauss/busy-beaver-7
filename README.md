# BB(7) Coq Proofs

Baseline: `7x2_open_8870546.txt` (`mhyuga`, `visvirial/busy-beaver-7`, `2026-12-22`; `0` overlap with `halt_main`, `halt_accel`, `nonhalt_cyclers_tc_accel`, or `#bb7` Dec 24–26 submissions).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_000.v .. FAR7_195.v`, `RRBA7_000.v .. RRBA7_4209.v`, `BSIM7_000.v .. BSIM7_15543.v`, `CTL7D_000.v .. CTL7D_6953.v`, `IND7_000.v .. IND7_151.v`, `BEC7_000.v .. BEC7_2159.v`, `SBC7_000.v .. SBC7_8164.v`) | `401,722` | Coq `8.20.1`, `0` `Admitted` (`FAR7`: `17,614` (`191` `coqchk -norec`); `RRBA7`: `18,945` (`3212` `vm_cast_no_check`); `BSIM7`: `17,149` (`16,977` halt, `172` non-halt; `15372` axiom-free `vm_cast_no_check`); `CTL7D`: `169,460` (`6954` `vm_cast_no_check`); `IND7`: `3,728` (`152` axiom-free `vm_cast_no_check`); `BEC7`: `52,353` (`2160` axiom-free `vm_cast_no_check`); `SBC7`: `122,475` (`8165` axiom-free `vm_cast_no_check`); 2 proven by >1 family) |
| `coq/Extra_*.v`, `bb7_children_offshoot_nonhalt.txt` | `90` | Coq `8.20.1`: `5/5` `coqchk -norec`, `0` `Admitted` (`57` `halt_accel` + `25` `gpulin34` children + `8` offshoot) |

Total: **`401,812`** formally verified Coq proofs. Lists: `bb7_coq_nonhalt.txt` (`384,745`), `bb7_coq_halt.txt` (`16,977`), and `bb7_children_offshoot_nonhalt.txt` (`90`).

Only formal Coq `8.20.1` proofs (`0` `Admitted`) are published here (`ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`).

## Additional Lists (Isolated)

- [`andrew_branch_holdouts/`](andrew_branch_holdouts/README.md) — **Andrew Ducharme's 4 branch holdout lists** (`35,914` input holdouts → `11,041` formally verified Coq `8.20.1` proofs: `9,845` halt, `1,196` non-halt, `0` `Admitted`, exact step/ops TSVs included).

## Releases & Cloning

| Tag | Scope | Total Coq Proofs |
| :--- | :--- | ---: |
| `v1-2026-12-27` | Dec 27 main baseline (`d7d18606`) | `252,203` |
| `v2-main-2026-12-29` | Main baseline v2 (`+149,609` new; notes in [`releases/v2-2026-12-29/`](releases/v2-2026-12-29/README.md)) | `401,812` |
| `v2-2026-12-29` | Main baseline v2 + isolated [`andrew_branch_holdouts/`](andrew_branch_holdouts/README.md) (`+11,041`) | `412,853` |

Uncompressed plain-text TM lists & halter `steps`/`ops`/`p` TSVs (Google Drive): https://drive.google.com/drive/folders/1axji6oGSyYUTK2Ia5HnHHkQogym2XLo4

```bash
# Latest release (shallow clone)
git clone --depth 1 https://github.com/BalthasarStrauss/busy-beaver-7.git

# Only Andrew Ducharme's 4 branch holdout lists (sparse checkout)
git clone --depth 1 --filter=blob:none --sparse https://github.com/BalthasarStrauss/busy-beaver-7.git
cd busy-beaver-7 && git sparse-checkout set andrew_branch_holdouts

# Previous Dec 27 release
git clone --depth 1 --branch v1-2026-12-27 https://github.com/BalthasarStrauss/busy-beaver-7.git
```

## Proof Families

| Prefix | Method / Coq Base | Axioms |
| :--- | :--- | :--- |
| `FAR7` | Explicit-DFA Finite Automata Reduction (`FAR7_Base.v`, `coqchk -norec`) | `PrimInt63` / `PArray` (`busycoq`) |
| `CTL7D` | `busycoq` `CTL72` (`RWL_mod`, `CPS_LRU`, `RNGS_mod_QSym`, orig/mir; `CTL7_Decider_Base.v`) | `PrimInt63` / `PArray` (`busycoq`) |
| `FAR7X` | Extended `CTL.FAR` functors (`RNGS_mod_FAR`, `CPS_LRU_QSym_FAR`, `RWL_mod_QSym_FAR`, `CPS_LRU_BD_FAR`, `NG_QSym_FAR`, `NG_cr_FAR`, `Ext_CTL`; `FAR7X_Base.v`) | `PrimInt63` / `PArray` (`busycoq`) |
| `RRBA7` | `busycoq` `RRBA` (`RRBA7_Base.v`, orig/mir) | `PrimInt63` / `PArray` (`busycoq`) |
| `BSIM7` | Accelerated block simulator for halters & cyclers (`BlockSim72.v`) | `0` (`Closed under the global context`) |
| `IND7` | `busycoq` `Inductive` non-halting prover (`IND7_Base.v`) | `0` (`Closed under the global context`) |
| `BEC7` | Binary-counter induction (`BEC` / `BEC_Pos`, orig/mir; `BEC7_Base.v` over `Inductive`) | `0` (`Closed under the global context`) |
| `SBC7` | Skelet binary-counter bell induction (`config_SBC`, orig/mir; `SBC7_Base.v` over `Inductive`) | `0` (`Closed under the global context`) |

## Verify

```bash
git clone --depth 1 https://github.com/BalthasarStrauss/busy-beaver-7.git
cd busy-beaver-7
sha256sum -c SHA256SUMS
./verify_coq.sh --sample   # fast smoke check (1 shard per family)
./verify_coq.sh            # full check: all coq/*.v shards
```
