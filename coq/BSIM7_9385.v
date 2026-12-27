(* BSIM7_9385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=434730458435197 ops=42163649 p=8 *)
Lemma bsim_9385_00 : halts (TM_from_str "1RB---_0RC0LC_1LD0RC_1LE1LB_0LG1LF_1RC1LA_0RF0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42163665). vm_cast_no_check (eq_refl (Some true)). Qed.
