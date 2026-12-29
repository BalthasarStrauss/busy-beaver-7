(* BSIM7_6627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=8167426950 ops=149041999 p=12 *)
Lemma bsim_6627_00 : ~ halts (TM_from_str "1RB1LE_1RC0RC_1RD0RB_1RE0RF_1LA0LE_0RG1LB_---1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 149042015). vm_cast_no_check (eq_refl (Some false)). Qed.
