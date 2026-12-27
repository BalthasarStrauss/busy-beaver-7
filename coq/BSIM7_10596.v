(* BSIM7_10596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40486558204655 ops=27611386 p=8 *)
Lemma bsim_10596_00 : halts (TM_from_str "1RB1RB_0RC1RG_1RD0LF_1RE0RA_1RF1RB_1LC0LF_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27611402). vm_cast_no_check (eq_refl (Some true)). Qed.
