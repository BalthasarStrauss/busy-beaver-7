(* BSIM7_15375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19923848814862 ops=20292867 p=12 *)
Lemma bsim_15375_00 : halts (TM_from_str "1RB1RC_1LC1RB_0LF1RD_---0RE_1LF0RA_0LG1RE_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20292883). vm_cast_no_check (eq_refl (Some true)). Qed.
