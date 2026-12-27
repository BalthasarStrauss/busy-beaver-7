(* BSIM7_11191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145047027355 ops=46546568 p=12 *)
Lemma bsim_11191_00 : halts (TM_from_str "1RB0RG_1LC1RF_1LC0LD_1RE1LD_0RC1RA_---1LA_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546584). vm_cast_no_check (eq_refl (Some true)). Qed.
