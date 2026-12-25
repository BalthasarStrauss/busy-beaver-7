(* BSIM7_578.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144455937519 ops=51795609 p=12 *)
Lemma bsim_578_00 : halts (TM_from_str "1RB0LF_0RC1RA_1LD1RG_0LD1LE_0RA---_1LA1RB_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51795625). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144494691470 ops=51795609 p=12 *)
Lemma bsim_578_01 : halts (TM_from_str "1RB0LF_0RC1RA_1LD1RG_1RE0LA_---1LD_1LA0RD_1LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51795625). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144404271018 ops=51796309 p=12 *)
Lemma bsim_578_02 : halts (TM_from_str "1RB0RG_0RC1RA_1LD1RF_0LE1LB_0RA0LC_0RC1LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51796325). vm_cast_no_check (eq_refl (Some true)). Qed.
