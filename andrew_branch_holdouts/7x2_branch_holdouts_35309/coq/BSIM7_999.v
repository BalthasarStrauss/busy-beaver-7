(* BSIM7_999.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203905810883 ops=1993401 p=12 *)
Lemma bsim_999_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203905810887 ops=1993401 p=12 *)
Lemma bsim_999_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203905810887 ops=1993401 p=12 *)
Lemma bsim_999_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.
