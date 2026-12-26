(* BSIM7_1642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31439277338 ops=22088931 p=12 *)
Lemma bsim_1642_00 : halts (TM_from_str "1RB0RE_0RC1RC_1LD1RA_1RA0LB_1LF1RE_1LG0LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22088947). vm_cast_no_check (eq_refl (Some true)). Qed.
