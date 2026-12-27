(* BSIM7_9463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151561189972 ops=42522799 p=12 *)
Lemma bsim_9463_00 : halts (TM_from_str "1RB1LG_1LC1LG_0RG1LD_1LE0LB_1RF0RA_---1RE_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42522815). vm_cast_no_check (eq_refl (Some true)). Qed.
