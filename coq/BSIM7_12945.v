(* BSIM7_12945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83400219281779 ops=41755842 p=12 *)
Lemma bsim_12945_00 : halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_0LE---_1LA1LC_0LG1LB_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41755858). vm_cast_no_check (eq_refl (Some true)). Qed.
