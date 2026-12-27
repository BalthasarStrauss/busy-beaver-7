(* BSIM7_9130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62083893722 ops=28733238 p=12 *)
Lemma bsim_9130_00 : halts (TM_from_str "1RB1RF_1LC1LD_0RE1LA_0LF1LC_1LB1RE_---0RG_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28733254). vm_cast_no_check (eq_refl (Some true)). Qed.
