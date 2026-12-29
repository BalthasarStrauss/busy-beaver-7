(* BSIM7_015.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=774726006 ops=141728 p=3 *)
Lemma bsim_015_00 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1LG_0RA0RE_1RE---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726005 ops=141728 p=3 *)
Lemma bsim_015_01 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1LG_0RA0RE_1RG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726005 ops=141728 p=3 *)
Lemma bsim_015_02 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA0RE_0LG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726005 ops=141728 p=3 *)
Lemma bsim_015_03 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA0RE_0RG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726006 ops=141728 p=3 *)
Lemma bsim_015_04 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD1RG_0RA0RE_1LE---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.
