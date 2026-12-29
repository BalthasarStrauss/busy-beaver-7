(* BSIM7_1916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3210049304164 ops=7700065 p=12 *)
Lemma bsim_1916_00 : halts (TM_from_str "1RB1LE_1RC1LF_0RD0RC_1LE1LB_0RB---_0LG0LA_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7700081). vm_cast_no_check (eq_refl (Some true)). Qed.
