(* BSIM7_2816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68520569351377 ops=35257610 p=12 *)
Lemma bsim_2816_00 : halts (TM_from_str "1RB0RC_1LC0RF_1LB1LD_0LE1LD_1RE1RF_0LG0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35257626). vm_cast_no_check (eq_refl (Some true)). Qed.
