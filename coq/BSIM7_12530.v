(* BSIM7_12530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923254428834 ops=33065193 p=12 *)
Lemma bsim_12530_00 : halts (TM_from_str "1RB1RA_1RC1RF_1LD0RG_---1LE_1LF1LE_0LG0LC_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
