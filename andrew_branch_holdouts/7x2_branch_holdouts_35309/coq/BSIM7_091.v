(* BSIM7_091.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 91) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24624690150 ops=400689 p=12 *)
Lemma bsim_091_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD1RE_0RF1LC_1RF1LB_---1RA_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 400705). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21475953051 ops=401941 p=12 *)
Lemma bsim_091_01 : halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE0RF_1RA1LC_1RG1LE_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 401957). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=3322029383 ops=411916 p=9 *)
Lemma bsim_091_02 : ~ halts (TM_from_str "1RB0LC_0LC1RD_0LA1LA_1RE1LB_0RF1RG_1LB0RA_0RA---") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 411932). vm_cast_no_check (eq_refl (Some false)). Qed.
