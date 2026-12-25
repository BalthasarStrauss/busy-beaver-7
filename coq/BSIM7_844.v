(* BSIM7_844.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124058504424237 ops=45212145 p=8 *)
Lemma bsim_844_00 : halts (TM_from_str "1RB0LB_1LC0RD_0LD0RA_1RA0RE_1LB0RF_0LC0RG_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45212161). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=600646075260896 ops=45229538 p=12 *)
Lemma bsim_844_01 : halts (TM_from_str "1RB0LG_0LB0LC_1LD1LC_1RE1LE_1LA1RF_1LE0RF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45229554). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=600646075260895 ops=45340974 p=12 *)
Lemma bsim_844_02 : halts (TM_from_str "1RB1LF_0LC0RG_1RD0RC_1RE1RD_1LA1RA_1RA0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45340990). vm_cast_no_check (eq_refl (Some true)). Qed.
