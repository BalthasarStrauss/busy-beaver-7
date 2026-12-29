(* BSIM7_911.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905078303 ops=1547613 p=12 *)
Lemma bsim_911_00 : halts (TM_from_str "1RB0RD_1LC1RB_---0RD_1RG1RE_1LF1RA_0LD0LF_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597823 ops=1547613 p=12 *)
Lemma bsim_911_01 : halts (TM_from_str "1RB0RD_1LC1RB_---0RD_1RG1RE_1LF1RA_0LD0LF_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905238451 ops=1547613 p=12 *)
Lemma bsim_911_02 : halts (TM_from_str "1RB0RG_1LC0LE_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.
