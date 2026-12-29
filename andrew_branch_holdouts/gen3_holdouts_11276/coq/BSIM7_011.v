(* BSIM7_011.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=12675586746 ops=279311 p=12 *)
Lemma bsim_011_00 : ~ halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD1LG_---1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=12675586752 ops=279311 p=12 *)
Lemma bsim_011_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD1LG_---1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675586752 ops=279311 p=12 *)
Lemma bsim_011_02 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD1RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.
