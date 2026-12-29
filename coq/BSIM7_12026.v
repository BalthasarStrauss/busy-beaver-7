(* BSIM7_12026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52948509226334 ops=31655029 p=12 *)
Lemma bsim_12026_00 : halts (TM_from_str "1RB0LC_1LC0RG_1RF1LD_1LE---_0RA1LB_0RG1LA_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31655045). vm_cast_no_check (eq_refl (Some true)). Qed.
