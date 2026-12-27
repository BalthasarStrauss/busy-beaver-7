(* BSIM7_1946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30468928852448 ops=28133167 p=12 *)
Lemma bsim_1946_00 : halts (TM_from_str "1RB0RA_0LC1RG_1LF1RD_0RE0RG_1RC0LA_0RB0LF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28133183). vm_cast_no_check (eq_refl (Some true)). Qed.
