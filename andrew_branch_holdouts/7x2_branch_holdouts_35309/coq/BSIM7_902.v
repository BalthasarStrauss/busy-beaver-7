(* BSIM7_902.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184684972816 ops=1547612 p=12 *)
Lemma bsim_902_00 : halts (TM_from_str "1RB1RG_1LC1RB_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684972804 ops=1547612 p=12 *)
Lemma bsim_902_01 : halts (TM_from_str "1RB1RG_1LC1RB_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684972806 ops=1547612 p=12 *)
Lemma bsim_902_02 : halts (TM_from_str "1RB1RG_1LC1RB_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.
