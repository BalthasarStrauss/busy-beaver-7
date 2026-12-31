(* BSIM7_15946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80488345381695 ops=27853367 p=10 *)
Lemma bsim_15946_00 : halts (TM_from_str "1RB0LE_0RC1RA_1RD0RB_1LA1RF_1LA0LE_0RG---_0RA1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27853383). vm_cast_no_check (eq_refl (Some true)). Qed.
