(* BSIM7_11829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61864271883 ops=27900431 p=12 *)
Lemma bsim_11829_00 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LB_0RF1RE_1LG1RD_0LE1RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27900447). vm_cast_no_check (eq_refl (Some true)). Qed.
