(* BSIM7_5682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28089553982563 ops=35942793 p=12 *)
Lemma bsim_5682_00 : halts (TM_from_str "1RB0RC_1LC1RF_0RD1LB_0LG1RE_0RA1RD_1RA0LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35942809). vm_cast_no_check (eq_refl (Some true)). Qed.
