(* BSIM7_10386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120866468679 ops=44328480 p=12 *)
Lemma bsim_10386_00 : halts (TM_from_str "1RB1LG_1LC1RD_0RF1RD_0RC1LE_---0LB_1LF0LG_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44328496). vm_cast_no_check (eq_refl (Some true)). Qed.
