(* BSIM7_384.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025623341 ops=706049 p=12 *)
Lemma bsim_384_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025923459 ops=706049 p=12 *)
Lemma bsim_384_01 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025623339 ops=706049 p=12 *)
Lemma bsim_384_02 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706065). vm_cast_no_check (eq_refl (Some true)). Qed.
