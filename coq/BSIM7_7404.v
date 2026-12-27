(* BSIM7_7404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27456366740930 ops=21309277 p=12 *)
Lemma bsim_7404_00 : halts (TM_from_str "1RB1LF_1RC1LG_0RD0RC_0LE1LB_0LA1LA_1LD1RB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21309293). vm_cast_no_check (eq_refl (Some true)). Qed.
