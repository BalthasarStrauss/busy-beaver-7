(* BSIM7_158.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54252048326 ops=577905 p=12 *)
Lemma bsim_158_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 577921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54251984562 ops=577905 p=12 *)
Lemma bsim_158_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 577921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120260790340 ops=651976 p=12 *)
Lemma bsim_158_02 : halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651992). vm_cast_no_check (eq_refl (Some true)). Qed.
