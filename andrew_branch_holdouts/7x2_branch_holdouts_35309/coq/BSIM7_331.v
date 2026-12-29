(* BSIM7_331.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18393197252 ops=659675 p=12 *)
Lemma bsim_331_00 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RD_1RC0LA_0RB0LF_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 659691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18393197253 ops=659675 p=12 *)
Lemma bsim_331_01 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RD_1RC0LA_0RB0LF_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 659691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18393197252 ops=659675 p=12 *)
Lemma bsim_331_02 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RD_1RC0LA_0RB0LF_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 659691). vm_cast_no_check (eq_refl (Some true)). Qed.
