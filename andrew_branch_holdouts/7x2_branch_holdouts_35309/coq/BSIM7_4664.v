(* BSIM7_4664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78624771544 ops=54821924 p=12 *)
Lemma bsim_4664_00 : halts (TM_from_str "1RB---_1LC1RB_1LG1LD_0RB0LE_1RF1LE_1RE0RB_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54821940). vm_cast_no_check (eq_refl (Some true)). Qed.
