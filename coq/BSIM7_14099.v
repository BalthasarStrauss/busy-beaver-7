(* BSIM7_14099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702647275498 ops=23630826 p=8 *)
Lemma bsim_14099_00 : halts (TM_from_str "1RB1LF_0LC1RD_1LA0RD_1LB0RE_0LB1RE_1LG0LA_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23630842). vm_cast_no_check (eq_refl (Some true)). Qed.
