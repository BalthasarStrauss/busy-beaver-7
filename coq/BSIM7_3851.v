(* BSIM7_3851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42125388422445 ops=29963150 p=7 *)
Lemma bsim_3851_00 : halts (TM_from_str "1RB0LA_1RC0LD_0RD0LE_1RE1RA_1LC1RF_0RG---_1LA0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29963166). vm_cast_no_check (eq_refl (Some true)). Qed.
