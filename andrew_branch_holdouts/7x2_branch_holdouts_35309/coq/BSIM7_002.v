(* BSIM7_002.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10737943305 ops=160701 p=9 *)
Lemma bsim_002_00 : halts (TM_from_str "1RB0LA_1RC0RB_1LD0LE_1LA0LE_1LF0RD_0LC0LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 160717). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943283 ops=160701 p=9 *)
Lemma bsim_002_01 : halts (TM_from_str "1RB0RG_1RC0RB_1LD0LE_1LA0LE_1LF0RD_0LC0LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 160717). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943292 ops=160701 p=9 *)
Lemma bsim_002_02 : halts (TM_from_str "1RB1RA_1RC0RB_1LD0LE_1LA0LE_1LF0RD_0LC0LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 160717). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943284 ops=160701 p=9 *)
Lemma bsim_002_03 : halts (TM_from_str "1RB1RF_1RC0RB_1LD0LE_1LA0LE_1LF0RD_0LC0LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 160717). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10737943283 ops=160701 p=9 *)
Lemma bsim_002_04 : halts (TM_from_str "1RB1RG_1RC0RB_1LD0LE_1LA0LE_1LF0RD_0LC0LG_1LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 160717). vm_cast_no_check (eq_refl (Some true)). Qed.
