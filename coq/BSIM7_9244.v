(* BSIM7_9244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821408594034 ops=41514166 p=8 *)
Lemma bsim_9244_00 : halts (TM_from_str "1RB1LF_0LC1RC_1LE0RD_1LB1RD_1RD1LF_1LG0LA_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514182). vm_cast_no_check (eq_refl (Some true)). Qed.
