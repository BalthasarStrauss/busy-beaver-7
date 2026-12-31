(* BSIM7_17124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78391785686407 ops=20771795 p=12 *)
Lemma bsim_17124_00 : halts (TM_from_str "1RB0LD_0LC0RE_1LD0LB_1LA0LG_0RA1RF_1RG---_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20771811). vm_cast_no_check (eq_refl (Some true)). Qed.
