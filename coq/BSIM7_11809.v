(* BSIM7_11809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27226745580 ops=26058531 p=12 *)
Lemma bsim_11809_00 : halts (TM_from_str "1RB---_1LC1RD_0LF0RB_1RE0RA_0RC1LC_0LG0LB_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26058547). vm_cast_no_check (eq_refl (Some true)). Qed.
