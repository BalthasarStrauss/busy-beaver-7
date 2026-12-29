(* BSIM7_014.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12675617583 ops=279312 p=12 *)
Lemma bsim_014_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC0LG_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279328). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675617583 ops=279312 p=12 *)
Lemma bsim_014_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC0LG_---1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279328). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675617583 ops=279312 p=12 *)
Lemma bsim_014_02 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC1LG_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279328). vm_cast_no_check (eq_refl (Some true)). Qed.
