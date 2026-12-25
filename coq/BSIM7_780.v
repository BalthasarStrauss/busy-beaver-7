(* BSIM7_780.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=276682561101575 ops=42300944 p=12 *)
Lemma bsim_780_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0LD_1RE1LF_1LF0RB_1RG0LF_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42300960). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=119545735550873 ops=42384328 p=10 *)
Lemma bsim_780_01 : halts (TM_from_str "1RB1RA_1LC0RA_1RE1LD_0LB1LF_---0RC_1LG1LE_1RA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42384344). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61863872202718 ops=42407967 p=12 *)
Lemma bsim_780_02 : halts (TM_from_str "1RB1RF_1LC1LD_---0LD_1RE1LD_1RF1LG_0RA1RA_1LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42407983). vm_cast_no_check (eq_refl (Some true)). Qed.
