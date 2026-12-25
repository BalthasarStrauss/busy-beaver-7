(* BSIM7_280.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512680146528 ops=48110405 p=12 *)
Lemma bsim_280_00 : halts (TM_from_str "1RB1RG_0RC1LC_0LD0RA_1LE0RA_1RA0LF_0LG---_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=446972037878 ops=52349136 p=12 *)
Lemma bsim_280_01 : halts (TM_from_str "1RB0RF_1LC1RB_1RG0RD_1LE1RD_---1LF_0LG1RA_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52349152). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=318501715453 ops=54277372 p=12 *)
Lemma bsim_280_02 : halts (TM_from_str "1RB1RF_0LC0RG_1LD1RC_0RD0LE_1LF0LF_1RA0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54277388). vm_cast_no_check (eq_refl (Some true)). Qed.
