(* BSIM7_5282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35744980240135 ops=31847370 p=12 *)
Lemma bsim_5282_00 : halts (TM_from_str "1RB0RG_1RC1RA_1LD1RG_1LB0LE_0LD0LF_1RD1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31847386). vm_cast_no_check (eq_refl (Some true)). Qed.
