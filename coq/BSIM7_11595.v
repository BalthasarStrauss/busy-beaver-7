(* BSIM7_11595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63853238245506 ops=35231373 p=12 *)
Lemma bsim_11595_00 : halts (TM_from_str "1RB---_0LC0LB_0RD1LB_1RE1RA_0RF1RE_1LB0RG_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231389). vm_cast_no_check (eq_refl (Some true)). Qed.
