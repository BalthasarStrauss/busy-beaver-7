(* BSIM7_11946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36661640812 ops=22151189 p=12 *)
Lemma bsim_11946_00 : halts (TM_from_str "1RB1RG_1RC1RD_1RD1RA_1LE0LC_---0LF_1RG1LF_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22151205). vm_cast_no_check (eq_refl (Some true)). Qed.
