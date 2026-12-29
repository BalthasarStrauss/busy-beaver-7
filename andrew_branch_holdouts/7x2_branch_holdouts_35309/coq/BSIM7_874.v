(* BSIM7_874.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905238396 ops=1547610 p=12 *)
Lemma bsim_874_00 : halts (TM_from_str "1RB1RG_1LC0LE_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684972802 ops=1547610 p=12 *)
Lemma bsim_874_01 : halts (TM_from_str "1RB1RG_1LC1RB_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597788 ops=1547610 p=12 *)
Lemma bsim_874_02 : halts (TM_from_str "1RB1RG_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.
