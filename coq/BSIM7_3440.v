(* BSIM7_3440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210876547224850 ops=39185581 p=12 *)
Lemma bsim_3440_00 : halts (TM_from_str "1RB0RE_1LC0RG_1RE0LD_1LC0LD_0RB1RF_0RA1RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39185597). vm_cast_no_check (eq_refl (Some true)). Qed.
