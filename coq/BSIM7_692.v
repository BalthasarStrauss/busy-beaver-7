(* BSIM7_692.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528704135409 ops=29471582 p=12 *)
Lemma bsim_692_00 : halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0RG_1RF1LG_0LD0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471598). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=94038275310354 ops=29471585 p=12 *)
Lemma bsim_692_01 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_0LE1RF_1RG---_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35923460812279 ops=29474867 p=10 *)
Lemma bsim_692_02 : halts (TM_from_str "1RB0RF_1LC0RC_0RD0LC_0LB1LE_1RA0LA_1RE0RG_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29474883). vm_cast_no_check (eq_refl (Some true)). Qed.
