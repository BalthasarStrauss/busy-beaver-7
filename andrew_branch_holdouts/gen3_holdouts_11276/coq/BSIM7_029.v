(* BSIM7_029.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 29) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=13235347732 ops=300569 p=12 *)
Lemma bsim_029_00 : ~ halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0RG---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 300585). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=13235347800 ops=300569 p=12 *)
Lemma bsim_029_01 : ~ halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1RE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 300585). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=13235347732 ops=300569 p=12 *)
Lemma bsim_029_02 : ~ halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1RG---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 300585). vm_cast_no_check (eq_refl (Some false)). Qed.
