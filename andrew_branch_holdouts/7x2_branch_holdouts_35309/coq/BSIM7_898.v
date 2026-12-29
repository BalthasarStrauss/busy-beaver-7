(* BSIM7_898.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=307807754092 ops=1547612 p=12 *)
Lemma bsim_898_00 : halts (TM_from_str "1RB1RG_1LC0LG_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=246246363452 ops=1547612 p=12 *)
Lemma bsim_898_01 : halts (TM_from_str "1RB1RG_1LC0LG_1LB0RD_1RA1RE_1LF1RC_0LD0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905879022 ops=1547612 p=12 *)
Lemma bsim_898_02 : halts (TM_from_str "1RB1RG_1LC0LG_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.
