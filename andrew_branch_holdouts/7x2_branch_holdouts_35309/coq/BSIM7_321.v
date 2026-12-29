(* BSIM7_321.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13792369907 ops=630705 p=12 *)
Lemma bsim_321_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0LE---_0LA1LE_1LE0LG_0LF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 630721). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33863372460 ops=631357 p=10 *)
Lemma bsim_321_01 : halts (TM_from_str "1RB0LG_1RC1LB_1RD1RF_1LE0RD_1RF0LE_0LG0RA_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 631373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33863372461 ops=631357 p=10 *)
Lemma bsim_321_02 : halts (TM_from_str "1RB0RF_1RC1LB_1RD1RF_1LE0RD_1RF0LE_0LG0RA_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 631373). vm_cast_no_check (eq_refl (Some true)). Qed.
