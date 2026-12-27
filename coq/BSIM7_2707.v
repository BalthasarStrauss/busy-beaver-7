(* BSIM7_2707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038804588591 ops=25216559 p=12 *)
Lemma bsim_2707_00 : halts (TM_from_str "1RB1RG_1LC1RF_0RD0LB_1LE1RC_1LC0LE_1RA---_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216575). vm_cast_no_check (eq_refl (Some true)). Qed.
