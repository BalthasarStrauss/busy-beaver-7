(* BSIM7_804.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52628949069 ops=25633862 p=12 *)
Lemma bsim_804_00 : halts (TM_from_str "1RB0RF_0RC1RG_1LD0LG_1RE1LB_---0LF_0RD1LF_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20483812683183 ops=25658379 p=12 *)
Lemma bsim_804_01 : halts (TM_from_str "1RB0RF_1LC1LF_1RD0LB_1RG0RE_1RA1RF_1RE0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25658395). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5975583242655 ops=25992765 p=12 *)
Lemma bsim_804_02 : halts (TM_from_str "1RB1RF_1LC0RA_0RC1LD_1LE0LG_0LF0LB_1RA0LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25992781). vm_cast_no_check (eq_refl (Some true)). Qed.
