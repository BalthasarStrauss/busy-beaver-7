(* BSIM7_296.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51541312494 ops=561682 p=12 *)
Lemma bsim_296_00 : halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LB_0RF0RG_0RA0RD_0RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 561698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541312484 ops=561682 p=12 *)
Lemma bsim_296_01 : halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LB_0RF0RG_0RA0RD_1RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 561698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18864925355 ops=568669 p=12 *)
Lemma bsim_296_02 : halts (TM_from_str "1RB1RD_1RC1RA_1LD1LC_0RB0RE_1RG1LF_0LC---_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 568685). vm_cast_no_check (eq_refl (Some true)). Qed.
