(* BSIM7_122.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086736 ops=447541 p=12 *)
Lemma bsim_122_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086752 ops=447541 p=12 *)
Lemma bsim_122_01 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086750 ops=447541 p=12 *)
Lemma bsim_122_02 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.
