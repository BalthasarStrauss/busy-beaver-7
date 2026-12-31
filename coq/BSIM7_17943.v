(* BSIM7_17943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14447910480096 ops=21411316 p=10 *)
Lemma bsim_17943_00 : halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_1LE0RA_0LF1LB_1LG1LD_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21411332). vm_cast_no_check (eq_refl (Some true)). Qed.
