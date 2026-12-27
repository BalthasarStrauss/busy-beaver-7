(* BSIM7_9646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61850480432 ops=27897245 p=12 *)
Lemma bsim_9646_00 : halts (TM_from_str "1RB0RD_0RC1RB_1LD1RE_1LA1LC_0LF0RC_---1LG_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27897261). vm_cast_no_check (eq_refl (Some true)). Qed.
