(* BSIM7_910.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597839 ops=1547613 p=12 *)
Lemma bsim_910_00 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1RB0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597822 ops=1547613 p=12 *)
Lemma bsim_910_01 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE1RA_0LC0LE_1RB0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905078303 ops=1547613 p=12 *)
Lemma bsim_910_02 : halts (TM_from_str "1RB0RD_1LC1RB_---0RD_1RG1RE_1LF1RA_0LD0LF_0LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.
