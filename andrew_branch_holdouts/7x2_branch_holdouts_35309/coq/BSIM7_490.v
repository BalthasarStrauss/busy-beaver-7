(* BSIM7_490.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527501625 ops=867974 p=12 *)
Lemma bsim_490_00 : halts (TM_from_str "1RB---_0LC1RA_0LD0LB_1RE0RD_1LF0RD_1LG0LE_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 867990). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33842224306 ops=879393 p=8 *)
Lemma bsim_490_01 : halts (TM_from_str "1RB1RC_1LC1LB_1LD0RA_1RC1LE_0LF0RG_0LB1LA_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 879409). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33842330222 ops=879393 p=8 *)
Lemma bsim_490_02 : halts (TM_from_str "1RB1RC_1LC1LB_1LD0RA_1RF1LE_0LF0RG_0LB1LA_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 879409). vm_cast_no_check (eq_refl (Some true)). Qed.
