(* BSIM7_1917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3210043579756 ops=7700065 p=12 *)
Lemma bsim_1917_00 : halts (TM_from_str "1RB1LE_1RC1LG_0RD0RC_1LE1LB_0LF---_1LB0RD_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7700081). vm_cast_no_check (eq_refl (Some true)). Qed.
