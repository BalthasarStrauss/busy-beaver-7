(* BSIM7_415.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25605022741222 ops=21311919 p=12 *)
Lemma bsim_415_00 : halts (TM_from_str "1RB1LA_1LC0RG_0RE1LD_0LC1LD_1RF0LG_---1RE_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21311935). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96246793570601 ops=22307463 p=12 *)
Lemma bsim_415_01 : halts (TM_from_str "1RB0RD_1RC1LF_1LD0RB_1RA0LE_1LF0RA_0LC1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307479). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=261913606193 ops=23322665 p=12 *)
Lemma bsim_415_02 : halts (TM_from_str "1RB0RG_1LC0LE_1RE0LD_1LA0RA_1LB0RF_1RE0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322681). vm_cast_no_check (eq_refl (Some true)). Qed.
