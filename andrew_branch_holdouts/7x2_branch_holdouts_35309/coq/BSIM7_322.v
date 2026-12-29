(* BSIM7_322.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33863372460 ops=631357 p=10 *)
Lemma bsim_322_00 : halts (TM_from_str "1RB0RG_1RC1LB_1RD1RF_1LE0RD_1RF0LE_0LG0RA_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 631373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33863372460 ops=631357 p=10 *)
Lemma bsim_322_01 : halts (TM_from_str "1RB1LG_1RC1LB_1RD1RF_1LE0RD_1RF0LE_0LG0RA_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 631373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33863372460 ops=631357 p=10 *)
Lemma bsim_322_02 : halts (TM_from_str "1RB1RG_1RC1LB_1RD1RF_1LE0RD_1RF0LE_0LG0RA_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 631373). vm_cast_no_check (eq_refl (Some true)). Qed.
