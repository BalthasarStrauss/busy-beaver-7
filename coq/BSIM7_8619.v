(* BSIM7_8619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14976139486950 ops=33254955 p=8 *)
Lemma bsim_8619_00 : halts (TM_from_str "1RB1LA_1LC0LG_1RD0LB_1RE0RD_1RF0RC_1LA---_0LC1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33254971). vm_cast_no_check (eq_refl (Some true)). Qed.
