(* BSIM7_580.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246781613731 ops=51827859 p=12 *)
Lemma bsim_580_00 : halts (TM_from_str "1RB1RF_1LC1RB_1LA1LD_1LB0LE_1RB0RB_1LG0RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51827875). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=216566881963 ops=51866647 p=12 *)
Lemma bsim_580_01 : halts (TM_from_str "1RB1RF_1LC1RA_1LG0RD_1RC0LE_1LF---_0LC0LA_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51866663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108347204360 ops=51875464 p=12 *)
Lemma bsim_580_02 : halts (TM_from_str "1RB1RD_1LC0LG_1RA0LB_1LE0RA_1RF1LD_---1RG_0LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51875480). vm_cast_no_check (eq_refl (Some true)). Qed.
