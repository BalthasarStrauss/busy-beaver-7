(* BSIM7_6642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150142313402 ops=38214243 p=8 *)
Lemma bsim_6642_00 : halts (TM_from_str "1RB0RB_1RC1LD_1RD1LC_0LB0LE_0LG0RF_1RA---_0LF0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38214259). vm_cast_no_check (eq_refl (Some true)). Qed.
