(* BSIM7_14507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56818721468 ops=22011940 p=12 *)
Lemma bsim_14507_00 : halts (TM_from_str "1RB1RC_1RC1RE_1LD1RA_1LE0LC_0LF0RB_0LG0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22011956). vm_cast_no_check (eq_refl (Some true)). Qed.
