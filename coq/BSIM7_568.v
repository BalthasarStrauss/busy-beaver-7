(* BSIM7_568.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724195559 ops=48018839 p=12 *)
Lemma bsim_568_00 : halts (TM_from_str "1RB1LF_1LC1RB_---1LD_1LE1RF_1LA1LG_0LC0RG_1LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83724189991 ops=48018839 p=12 *)
Lemma bsim_568_01 : halts (TM_from_str "1RB1LF_1LC1RE_1LA1LD_1LC1RF_1LF1RB_0LG0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018855). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=83724182962 ops=48018848 p=12 *)
Lemma bsim_568_02 : ~ halts (TM_from_str "1RB1RF_1LC1RE_---1LD_1RE1LC_0RE1RF_1RA1LG_0RE0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 48018864). vm_cast_no_check (eq_refl (Some false)). Qed.
