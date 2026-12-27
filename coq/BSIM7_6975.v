(* BSIM7_6975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20698354989361 ops=26041197 p=12 *)
Lemma bsim_6975_00 : halts (TM_from_str "1RB0LF_0RC0LA_1LD0RB_1LE0LG_1RC1LF_0LC0LB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26041213). vm_cast_no_check (eq_refl (Some true)). Qed.
