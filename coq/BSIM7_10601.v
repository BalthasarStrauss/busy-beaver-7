(* BSIM7_10601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22368256735 ops=28148695 p=9 *)
Lemma bsim_10601_00 : halts (TM_from_str "1RB0RG_0LC1RC_1RE0LD_1LB1LD_0RF1RC_1RA0RB_---0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28148711). vm_cast_no_check (eq_refl (Some true)). Qed.
