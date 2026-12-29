(* BSIM7_013.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=774726007 ops=141728 p=3 *)
Lemma bsim_013_00 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0LG_0RA0RE_1RG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726007 ops=141728 p=3 *)
Lemma bsim_013_01 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0RG_0RA0RE_0LG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726005 ops=141728 p=3 *)
Lemma bsim_013_02 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0RG_0RA0RE_0RG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726007 ops=141728 p=3 *)
Lemma bsim_013_03 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0RG_0RA0RE_1LG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726005 ops=141728 p=3 *)
Lemma bsim_013_04 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0RG_0RA0RE_1RG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.
