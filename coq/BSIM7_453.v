(* BSIM7_453.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153058847479555 ops=42642613 p=12 *)
Lemma bsim_453_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA1RF_1RE0LE_1RA1LE_1RG0RD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42642629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43839511430 ops=44008951 p=12 *)
Lemma bsim_453_01 : halts (TM_from_str "1RB0RF_1LC1RD_1LD1RC_---0RE_1RA1LE_1LG1RF_0LE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44008967). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125574911877 ops=48018846 p=12 *)
Lemma bsim_453_02 : halts (TM_from_str "1RB1LB_1LC1RF_1RD0RA_0RF0LE_1RA1LD_0LG1RE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018862). vm_cast_no_check (eq_refl (Some true)). Qed.
