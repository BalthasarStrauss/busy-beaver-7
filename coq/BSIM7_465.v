(* BSIM7_465.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427258345674 ops=49537762 p=12 *)
Lemma bsim_465_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RG1LD_0LE---_0LF1LC_0LB1RF_0RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49537778). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=88400442203 ops=51372442 p=12 *)
Lemma bsim_465_01 : halts (TM_from_str "1RB0LB_1RC1LE_1LD1RG_1RF1LA_1RD0LE_0RD1RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51372458). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144729591221053 ops=54100175 p=12 *)
Lemma bsim_465_02 : halts (TM_from_str "1RB0LD_1RC---_1LD0RE_0LA1LD_0RF1RF_1RG1RC_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54100191). vm_cast_no_check (eq_refl (Some true)). Qed.
