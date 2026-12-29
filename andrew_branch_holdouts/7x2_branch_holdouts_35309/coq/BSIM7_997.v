(* BSIM7_997.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152929718849 ops=1993401 p=12 *)
Lemma bsim_997_00 : halts (TM_from_str "1RB0LB_1RC---_0RD0RC_1RE1RC_0LF1LE_1RC1LG_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203905810885 ops=1993401 p=12 *)
Lemma bsim_997_01 : halts (TM_from_str "1RB0LB_1RC---_0RD0RC_1RE1RC_0LF1LE_1RC1LG_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152929718849 ops=1993401 p=12 *)
Lemma bsim_997_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE0LA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.
