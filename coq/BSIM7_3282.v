(* BSIM7_3282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83399976944290 ops=35231370 p=12 *)
Lemma bsim_3282_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD1LE_1LA1RD_0LF0LG_1LB1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231386). vm_cast_no_check (eq_refl (Some true)). Qed.
