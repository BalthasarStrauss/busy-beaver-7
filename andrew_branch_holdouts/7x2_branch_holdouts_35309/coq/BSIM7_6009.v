(* BSIM7_6009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109892 ops=88784011 p=9 *)
Lemma bsim_6009_00 : halts (TM_from_str "1RB0LG_1LB1RC_0LD1RC_---1RE_1RF1LE_1LA0RB_0LC0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784027). vm_cast_no_check (eq_refl (Some true)). Qed.
