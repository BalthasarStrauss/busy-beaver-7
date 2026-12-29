(* BSIM7_998.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152929718851 ops=1993401 p=12 *)
Lemma bsim_998_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE0LA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152929718851 ops=1993401 p=12 *)
Lemma bsim_998_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE0LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152929718849 ops=1993401 p=12 *)
Lemma bsim_998_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE0LA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.
