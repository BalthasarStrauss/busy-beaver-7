(* BSIM7_13725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66896560912559 ops=21282316 p=12 *)
Lemma bsim_13725_00 : halts (TM_from_str "1RB0LC_1RC0RA_1LD1RG_1RE0LD_1LB0RF_1LA---_0RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21282332). vm_cast_no_check (eq_refl (Some true)). Qed.
