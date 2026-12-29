(* BSIM7_11664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=229618537519980 ops=47529875 p=12 *)
Lemma bsim_11664_00 : halts (TM_from_str "1RB0LF_0RC1RB_1LD0RD_0LE0RD_1LA0LB_---0LG_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47529891). vm_cast_no_check (eq_refl (Some true)). Qed.
