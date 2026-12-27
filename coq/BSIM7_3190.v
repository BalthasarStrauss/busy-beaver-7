(* BSIM7_3190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13186461097520 ops=22646226 p=12 *)
Lemma bsim_3190_00 : halts (TM_from_str "1RB1LE_1LC0RD_0LE1LA_1RF1RA_0LC0RB_0RA1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22646242). vm_cast_no_check (eq_refl (Some true)). Qed.
