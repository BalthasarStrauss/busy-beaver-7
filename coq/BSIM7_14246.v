(* BSIM7_14246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11565844028363 ops=22479375 p=10 *)
Lemma bsim_14246_00 : halts (TM_from_str "1RB1RF_1LC0RB_0RE0LD_0LC1LD_1RA1LF_0RG---_0RB1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22479391). vm_cast_no_check (eq_refl (Some true)). Qed.
