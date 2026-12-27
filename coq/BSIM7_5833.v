(* BSIM7_5833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1170447410407 ops=34303922 p=6 *)
Lemma bsim_5833_00 : halts (TM_from_str "1RB---_1LC0RG_1RF1LD_1RE0LB_1RB0LD_1RG1RA_0RE1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34303938). vm_cast_no_check (eq_refl (Some true)). Qed.
