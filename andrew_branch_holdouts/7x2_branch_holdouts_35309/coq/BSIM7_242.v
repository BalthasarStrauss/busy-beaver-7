(* BSIM7_242.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10185314408 ops=500771 p=12 *)
Lemma bsim_242_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB0RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500787). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10185101668 ops=500771 p=12 *)
Lemma bsim_242_01 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500787). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580064642 ops=500771 p=12 *)
Lemma bsim_242_02 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1RF0LA_0LB1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500787). vm_cast_no_check (eq_refl (Some true)). Qed.
