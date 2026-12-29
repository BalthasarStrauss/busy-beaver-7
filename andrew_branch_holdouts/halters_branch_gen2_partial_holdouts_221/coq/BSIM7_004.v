(* BSIM7_004.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=774408513 ops=141723 p=3 *)
Lemma bsim_004_00 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB0LG_0LF---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141739). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408513 ops=141723 p=3 *)
Lemma bsim_004_01 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB0LG_1LF---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141739). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408513 ops=141723 p=3 *)
Lemma bsim_004_02 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1LG_0LF---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141739). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408513 ops=141723 p=3 *)
Lemma bsim_004_03 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1LG_1LF---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141739). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968283690 ops=141728 p=3 *)
Lemma bsim_004_04 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB0LG_---0LG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.
