(* BSIM7_002.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=774408510 ops=141722 p=3 *)
Lemma bsim_002_00 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1LG_1LG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408512 ops=141722 p=3 *)
Lemma bsim_002_01 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1LG_1RC---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408511 ops=141722 p=3 *)
Lemma bsim_002_02 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1LG_1RF---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408510 ops=141722 p=3 *)
Lemma bsim_002_03 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1LG_1RG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774408510 ops=141722 p=3 *)
Lemma bsim_002_04 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB1RG_0LG---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.
