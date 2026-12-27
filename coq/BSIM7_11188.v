(* BSIM7_11188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145068621012 ops=46546568 p=12 *)
Lemma bsim_11188_00 : halts (TM_from_str "1RB0RF_1LC1LE_1LB0LD_1RE1LD_0RC1RA_1RG0RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546584). vm_cast_no_check (eq_refl (Some true)). Qed.
