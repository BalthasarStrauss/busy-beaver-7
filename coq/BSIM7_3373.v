(* BSIM7_3373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96437198661 ops=38603754 p=12 *)
Lemma bsim_3373_00 : halts (TM_from_str "1RB1LG_0RC0LF_0RD1RC_1LE1LG_1LB0LA_---0LA_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38603770). vm_cast_no_check (eq_refl (Some true)). Qed.
