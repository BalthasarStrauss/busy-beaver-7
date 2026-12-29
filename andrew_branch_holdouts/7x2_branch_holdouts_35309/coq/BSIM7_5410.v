(* BSIM7_5410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148180970341 ops=87855188 p=10 *)
Lemma bsim_5410_00 : halts (TM_from_str "1RB1LG_1RC1LB_0RD1RA_1LD0RE_1LF1RE_1LG0LB_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855204). vm_cast_no_check (eq_refl (Some true)). Qed.
