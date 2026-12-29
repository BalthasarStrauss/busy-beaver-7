(* BSIM7_543.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15200371028 ops=1094436 p=12 *)
Lemma bsim_543_00 : halts (TM_from_str "1RB1RG_0LC1RC_1RA0RD_1LE0RB_0LF---_1RF1LB_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094452). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64964530621 ops=1094945 p=12 *)
Lemma bsim_543_01 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LG_1LB0RD_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094961). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64964530621 ops=1094945 p=12 *)
Lemma bsim_543_02 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LG_1LB0RG_1LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1094961). vm_cast_no_check (eq_refl (Some true)). Qed.
