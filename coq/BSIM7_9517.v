(* BSIM7_9517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172366890048415 ops=42622086 p=12 *)
Lemma bsim_9517_00 : halts (TM_from_str "1RB0RB_1LC1RA_1RB1LD_0LE1LF_1LC0LB_0LG1LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42622102). vm_cast_no_check (eq_refl (Some true)). Qed.
