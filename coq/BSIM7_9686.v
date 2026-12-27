(* BSIM7_9686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=77008115060 ops=33285839 p=6 *)
Lemma bsim_9686_00 : ~ halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RF1RG_1RE---_1LC1RF") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 33285855). vm_cast_no_check (eq_refl (Some false)). Qed.
