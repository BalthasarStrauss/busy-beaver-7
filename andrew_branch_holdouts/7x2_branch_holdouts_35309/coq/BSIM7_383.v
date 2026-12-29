(* BSIM7_383.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025623341 ops=706049 p=12 *)
Lemma bsim_383_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LG_1LB0RD_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025623351 ops=706049 p=12 *)
Lemma bsim_383_01 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LG_1LB0RD_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025623351 ops=706049 p=12 *)
Lemma bsim_383_02 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LG_0LF0LG_1LB0RD_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.
