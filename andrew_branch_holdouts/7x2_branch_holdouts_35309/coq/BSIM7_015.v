(* BSIM7_015.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12675648372 ops=279311 p=12 *)
Lemma bsim_015_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_0RF1RB_0LG0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675617560 ops=279311 p=12 *)
Lemma bsim_015_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_0RF1RB_0LG0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12675648373 ops=279311 p=12 *)
Lemma bsim_015_02 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_0RF1RB_0LG1LF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 279327). vm_cast_no_check (eq_refl (Some true)). Qed.
