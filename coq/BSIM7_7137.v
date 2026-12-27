(* BSIM7_7137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188933987 ops=26450485 p=12 *)
Lemma bsim_7137_00 : halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_0RA1LF_1RA---_0LG0LD_0RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.
