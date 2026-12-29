(* BSIM7_240.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13580171012 ops=500363 p=12 *)
Lemma bsim_240_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LG_1LB0RD_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580171012 ops=500363 p=12 *)
Lemma bsim_240_01 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LG_0LF0LG_1LB0RD_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580171004 ops=500363 p=12 *)
Lemma bsim_240_02 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.
