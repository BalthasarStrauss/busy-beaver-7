(* BSIM7_2223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87516623327 ops=31304675 p=12 *)
Lemma bsim_2223_00 : halts (TM_from_str "1RB0LC_1LC1RD_0RB1LB_0RA1LE_1RG0LF_1LE1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
