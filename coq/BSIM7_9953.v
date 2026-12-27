(* BSIM7_9953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=128946862784 ops=43499570 p=6 *)
Lemma bsim_9953_00 : ~ halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RF1RG_0LG---_1LC1RC") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 43499586). vm_cast_no_check (eq_refl (Some false)). Qed.
