(* BSIM7_6230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31722878967 ops=37841828 p=12 *)
Lemma bsim_6230_00 : halts (TM_from_str "1RB0RC_1RC1LB_0RD0LE_1RE1LG_1LF1RG_1LB1LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37841844). vm_cast_no_check (eq_refl (Some true)). Qed.
