(* BSIM7_949.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217329109274 ops=20462777 p=12 *)
Lemma bsim_949_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RB1LC_0RF0RF_1RG0RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5217333790370 ops=20462777 p=12 *)
Lemma bsim_949_01 : halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LC_1RG0RA_1LA0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20462793). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=60670584794 ops=20483309 p=12 *)
Lemma bsim_949_02 : halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_0LE0RG_0RF1LA_1RA0RD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20483325). vm_cast_no_check (eq_refl (Some true)). Qed.
