(* BSIM7_803.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87637036851 ops=25633839 p=12 *)
Lemma bsim_803_00 : halts (TM_from_str "1RB0LC_1RC0LC_1LD1RC_---1LE_0LG1LF_1LA1RG_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633855). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87625361512 ops=25633862 p=12 *)
Lemma bsim_803_01 : halts (TM_from_str "1RB0RD_1RC1RG_0LD1LA_0RE1LD_---0LF_1RA0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=105152755814 ops=25633862 p=12 *)
Lemma bsim_803_02 : halts (TM_from_str "1RB0RD_1RC1RG_0LD1LA_0RE1LD_---0LF_1RA1LB_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
