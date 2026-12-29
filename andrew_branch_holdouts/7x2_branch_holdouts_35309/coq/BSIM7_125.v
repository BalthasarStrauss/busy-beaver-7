(* BSIM7_125.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086744 ops=447543 p=12 *)
Lemma bsim_125_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RG0LF_1RD---_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447559). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086765 ops=447544 p=12 *)
Lemma bsim_125_01 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447560). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086769 ops=447544 p=12 *)
Lemma bsim_125_02 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447560). vm_cast_no_check (eq_refl (Some true)). Qed.
