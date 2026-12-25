(* BSIM7_563.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95941642548 ops=43649323 p=12 *)
Lemma bsim_563_00 : halts (TM_from_str "1RB1RD_1LC0RF_1RD1LC_1RA0LE_1RF1LD_1RG0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43649339). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=223445648238 ops=43674247 p=12 *)
Lemma bsim_563_01 : halts (TM_from_str "1RB1LC_0LC1LG_1RE0LD_0RE0RA_1RF1RC_0LG1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43674263). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144565148398 ops=44809696 p=12 *)
Lemma bsim_563_02 : halts (TM_from_str "1RB0LF_1RC0LG_1RD0RF_1RE1LD_0LF0RC_0LB1LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44809712). vm_cast_no_check (eq_refl (Some true)). Qed.
