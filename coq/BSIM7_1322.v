(* BSIM7_1322.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62550069391507 ops=22730467 p=10 *)
Lemma bsim_1322_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA0LF_1RC1RA_0LG1RB_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730483). vm_cast_no_check (eq_refl (Some true)). Qed.
