(* BSIM7_3141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56407792552001 ops=37801854 p=12 *)
Lemma bsim_3141_00 : halts (TM_from_str "1RB---_1RC0LB_1RD1LG_0RE0RD_1RF1RD_0LC1LF_1LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37801870). vm_cast_no_check (eq_refl (Some true)). Qed.
