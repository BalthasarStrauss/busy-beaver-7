(* BSIM7_619.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123006955069 ops=66077278 p=12 *)
Lemma bsim_619_00 : halts (TM_from_str "1RB1RD_0LC1RF_0RD1LC_1RA1LE_0RA0LD_0RG1RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66077294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=244024016185 ops=66704916 p=12 *)
Lemma bsim_619_01 : halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1LE1LD_0LC1LF_1RG0LE_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66704932). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=214190253908 ops=68570151 p=12 *)
Lemma bsim_619_02 : halts (TM_from_str "1RB1RA_1LC1LD_1RE1LD_0LB0LF_---1RC_0LA1RG_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68570167). vm_cast_no_check (eq_refl (Some true)). Qed.
