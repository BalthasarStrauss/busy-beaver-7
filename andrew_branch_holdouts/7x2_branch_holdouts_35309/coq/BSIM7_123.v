(* BSIM7_123.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086749 ops=447541 p=12 *)
Lemma bsim_123_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RG0RF_---0LB_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702459909 ops=447541 p=12 *)
Lemma bsim_123_01 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RG1RF_---1LD_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13373781441 ops=447541 p=12 *)
Lemma bsim_123_02 : halts (TM_from_str "1RB1RF_1LC0LB_1RA0RD_1RE1LE_1LB---_0RG0RB_1RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.
