(* BSIM7_773.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43512555204233 ops=40496489 p=8 *)
Lemma bsim_773_00 : halts (TM_from_str "1RB0LE_1LC1RG_0RA1LD_0LE1RF_1RC1LD_---1LE_1RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42968649116957 ops=40496489 p=8 *)
Lemma bsim_773_01 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_0LC1RA_0RF0RA_---0LG_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29189680113459 ops=40496489 p=8 *)
Lemma bsim_773_02 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1RD_1RC1LE_0LD1LE_---0RA_1RD0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
