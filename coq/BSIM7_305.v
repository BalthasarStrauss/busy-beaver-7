(* BSIM7_305.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=575080702172015 ops=52504658 p=12 *)
Lemma bsim_305_00 : halts (TM_from_str "1RB1LE_0RC0RG_1LD1RD_1LE1RA_1RF0LE_0LD---_0LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52504674). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107965146337222 ops=52721047 p=7 *)
Lemma bsim_305_01 : halts (TM_from_str "1RB---_1LC0RF_1RE1LD_0LE0RG_0RA0LD_1LC1RC_1RB0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 52721063). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270913037791 ops=52975614 p=12 *)
Lemma bsim_305_02 : halts (TM_from_str "1RB0LF_1RC1LE_1RD1RB_1LB1LA_1RD0LD_0RG1RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52975630). vm_cast_no_check (eq_refl (Some true)). Qed.
