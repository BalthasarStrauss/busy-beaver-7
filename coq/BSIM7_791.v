(* BSIM7_791.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57373068147494 ops=20917602 p=12 *)
Lemma bsim_791_00 : halts (TM_from_str "1RB0RG_0RC0RD_0RD---_1LE0LD_1LF1LG_0LE0RD_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20917618). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64745838294 ops=21075677 p=12 *)
Lemma bsim_791_01 : halts (TM_from_str "1RB1LE_1LC1RB_1RA1LD_0LB0LE_0LG0LF_1RF0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=991366019476 ops=21082791 p=9 *)
Lemma bsim_791_02 : halts (TM_from_str "1RB0RG_1RC0RF_0LD1RF_1LE1LD_0RB0LG_---1RA_1RB0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21082807). vm_cast_no_check (eq_refl (Some true)). Qed.
