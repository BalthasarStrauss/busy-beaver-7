(* BSIM7_018.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12675617609 ops=279314 p=12 *)
Lemma bsim_018_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC0LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279330). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675586795 ops=279314 p=12 *)
Lemma bsim_018_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD0LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279330). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13308621446 ops=286203 p=12 *)
Lemma bsim_018_02 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 286219). vm_cast_no_check (eq_refl (Some true)). Qed.
