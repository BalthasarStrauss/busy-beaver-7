(* BSIM7_417.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12501440493337 ops=28051967 p=10 *)
Lemma bsim_417_00 : halts (TM_from_str "1RB0RE_1RC1LD_1LB1RF_0RE0LB_1RA0LA_0RG1RE_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28051983). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71254832087323 ops=29958575 p=12 *)
Lemma bsim_417_01 : halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1LB1LG_1RF1RF_1LA0RF_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29958591). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74583211175582 ops=30682374 p=12 *)
Lemma bsim_417_02 : halts (TM_from_str "1RB1LC_1LC1LD_1RD0LC_1RE1RF_0LA0LB_---0RG_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
