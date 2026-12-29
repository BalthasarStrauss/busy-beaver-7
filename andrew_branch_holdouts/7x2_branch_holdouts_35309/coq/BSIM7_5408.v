(* BSIM7_5408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148180970342 ops=87855188 p=10 *)
Lemma bsim_5408_00 : halts (TM_from_str "1RB1LG_1RC1LB_0RD1RA_1LD0RE_1LF1RE_0RA0LB_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855204). vm_cast_no_check (eq_refl (Some true)). Qed.
