(* BSIM7_16454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73212374923678 ops=20431909 p=12 *)
Lemma bsim_16454_00 : halts (TM_from_str "1RB1RC_0RC1RG_0RD0LF_1RE0LA_1LC1RA_1LE1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20431925). vm_cast_no_check (eq_refl (Some true)). Qed.
