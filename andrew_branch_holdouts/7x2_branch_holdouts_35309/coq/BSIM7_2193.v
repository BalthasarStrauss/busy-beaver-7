(* BSIM7_2193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148625801645 ops=10337076 p=4 *)
Lemma bsim_2193_00 : halts (TM_from_str "1RB1RD_1LB0RC_1RF0RD_1RE0RA_0RF0LE_1LG1RA_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 10337092). vm_cast_no_check (eq_refl (Some true)). Qed.
