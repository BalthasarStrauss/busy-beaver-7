(* BSIM7_021.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 21) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15210747993 ops=279311 p=12 *)
Lemma bsim_021_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RG0LF_---1RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15210717181 ops=279311 p=12 *)
Lemma bsim_021_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RG0LF_---1RA_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11470872999 ops=285790 p=12 *)
Lemma bsim_021_02 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA0RF_0LA0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 285806). vm_cast_no_check (eq_refl (Some true)). Qed.
