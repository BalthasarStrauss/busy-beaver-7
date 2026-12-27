(* BSIM7_5135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20698354615533 ops=26041197 p=12 *)
Lemma bsim_5135_00 : halts (TM_from_str "1RB0LG_0RC0LA_1LD0RB_1LE1RB_1RC1LF_0LC0LB_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26041213). vm_cast_no_check (eq_refl (Some true)). Qed.
