(* BSIM7_284.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40002620479 ops=552413 p=12 *)
Lemma bsim_284_00 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 552429). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18863847873 ops=554911 p=12 *)
Lemma bsim_284_01 : halts (TM_from_str "1RB1RA_0LC0LE_1LA1LD_1LC1LB_1LG1RF_0RA---_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 554927). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18863973857 ops=554911 p=12 *)
Lemma bsim_284_02 : halts (TM_from_str "1RB1RA_0LC0LE_1LA1LD_1LC1LB_1LG1RF_0RA---_0RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 554927). vm_cast_no_check (eq_refl (Some true)). Qed.
