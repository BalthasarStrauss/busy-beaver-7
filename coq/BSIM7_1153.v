(* BSIM7_1153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9913636796743 ops=22479375 p=10 *)
Lemma bsim_1153_00 : halts (TM_from_str "1RB1RF_1LC0RB_0RE0LD_0LC1LD_1RA1RC_1RG---_1LB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22479391). vm_cast_no_check (eq_refl (Some true)). Qed.
