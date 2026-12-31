# BB(7) Coq Proofs

Baseline: `7x2_open_8870546.txt` (`mhyuga`, `visvirial/busy-beaver-7`, `2026-12-22`; `0` overlap with `halt_main`, `halt_accel`, `nonhalt_cyclers_tc_accel`, or `#bb7` Dec 24–26 submissions).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_000.v .. FAR7_195.v`, `RRBA7_000.v .. RRBA7_4265.v`, `BSIM7_000.v .. BSIM7_18895.v`, `CTL7D_000.v .. CTL7D_7045.v`, `IND7_000.v .. IND7_151.v`, `BEC7_000.v .. BEC7_3210.v`, `SBC7_000.v .. SBC7_20426.v`) | `609,930` | Coq `8.20.1`, `0` `Admitted` (`FAR7`: `17,614` (`191` `coqchk -norec`); `RRBA7`: `18,959` (`3218` `vm_cast_no_check`); `BSIM7`: `20,502` (`20,290` halt, `212` non-halt; `18724` axiom-free `vm_cast_no_check`); `CTL7D`: `171,499` (`7046` `vm_cast_no_check`); `IND7`: `3,728` (`152` axiom-free `vm_cast_no_check`); `BEC7`: `71,256` (`3211` axiom-free `vm_cast_no_check`); `SBC7`: `306,374` (`20427` axiom-free `vm_cast_no_check`); 2 proven by >1 family) |
| `coq/Extra_*.v`, `bb7_children_offshoot_nonhalt.txt` | `90` | Coq `8.20.1`: `5/5` `coqchk -norec`, `0` `Admitted` (`57` `halt_accel` + `25` `gpulin34` children + `8` offshoot) |
| [`andrew_branch_holdouts/`](andrew_branch_holdouts/) | `25,323` | Coq `8.20.1`, `0` `Admitted` (`12,866` halt, `12,457` non-halt across 6 branch holdout lists) |

Total: **`610,020`** formally verified Coq proofs. Lists: `bb7_coq_nonhalt.txt` (`589,640`), `bb7_coq_halt.txt` (`20,290`), and `bb7_children_offshoot_nonhalt.txt` (`90`).

Only formal Coq `8.20.1` proofs (`0` `Admitted`) are published here (`ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`).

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
