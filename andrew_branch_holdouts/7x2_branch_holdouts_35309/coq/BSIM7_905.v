(* BSIM7_905.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597792 ops=1547612 p=12 *)
Lemma bsim_905_00 : halts (TM_from_str "1RB1RG_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684972839 ops=1547613 p=12 *)
Lemma bsim_905_01 : halts (TM_from_str "1RB0RB_1LC1RB_---0RD_1RA1RE_1LF1RG_0LD0LF_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597823 ops=1547613 p=12 *)
Lemma bsim_905_02 : halts (TM_from_str "1RB0RB_1LC1RB_---0RD_1RA1RE_1LF1RG_0LD0LF_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.
