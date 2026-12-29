(* BSIM7_012.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12675617560 ops=279311 p=12 *)
Lemma bsim_012_00 : halts (TM_from_str "1RB---_0RC1RF_0RD1RC_1LD1LE_1RB0LE_1RG1RB_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675617560 ops=279311 p=12 *)
Lemma bsim_012_01 : halts (TM_from_str "1RB---_0RC1RF_0RD1RC_1LD1LE_1RB0LE_1RG1RB_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675617560 ops=279311 p=12 *)
Lemma bsim_012_02 : halts (TM_from_str "1RB---_0RC1RF_0RD1RC_1LD1LE_1RB0LE_1RG1RB_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.
