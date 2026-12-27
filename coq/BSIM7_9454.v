(* BSIM7_9454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=774056546672738 ops=42467407 p=12 *)
Lemma bsim_9454_00 : halts (TM_from_str "1RB0RA_0LC0LD_1RA1LB_0LE1RE_1RF1LG_0RA0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42467423). vm_cast_no_check (eq_refl (Some true)). Qed.
