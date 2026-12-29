(* BSIM7_4109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43839511377 ops=44008951 p=12 *)
Lemma bsim_4109_00 : halts (TM_from_str "1RB0RD_1RC1RG_0RD---_1LE1RD_0LF0LF_1RA1LF_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44008967). vm_cast_no_check (eq_refl (Some true)). Qed.
