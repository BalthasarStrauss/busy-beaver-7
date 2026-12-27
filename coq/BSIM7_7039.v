(* BSIM7_7039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1170447410407 ops=34303922 p=6 *)
Lemma bsim_7039_00 : halts (TM_from_str "1RB0LD_1LC0RG_1RE1LD_1RA0LB_1RG1RF_1RB---_0RA1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34303938). vm_cast_no_check (eq_refl (Some true)). Qed.
