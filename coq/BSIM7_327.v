(* BSIM7_327.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48699224423 ops=22651311 p=12 *)
Lemma bsim_327_00 : halts (TM_from_str "1RB0RC_1RC0RA_0RD0LF_0LE0RD_1LA1LF_1LE1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22651327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70121310674 ops=25633862 p=12 *)
Lemma bsim_327_01 : halts (TM_from_str "1RB0RE_1RC1RF_0LD1LA_1RC1LD_0RG0LF_1RA1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57350741384 ops=62077067 p=3 *)
Lemma bsim_327_02 : halts (TM_from_str "1RB---_1LC0RG_1RD1LB_0LB0RE_1RC0RF_0LB1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 62077083). vm_cast_no_check (eq_refl (Some true)). Qed.
