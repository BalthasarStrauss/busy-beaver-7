(* BSIM7_2413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72378145003093 ops=33344746 p=10 *)
Lemma bsim_2413_00 : halts (TM_from_str "1RB0RA_1LC1RA_0RE1LD_1LE0LC_0RF0LG_1LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33344762). vm_cast_no_check (eq_refl (Some true)). Qed.
