(* BSIM7_4641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66896543736663 ops=21282316 p=12 *)
Lemma bsim_4641_00 : halts (TM_from_str "1RB0LC_1RC0RA_1LD1RG_1RE0LD_1LB1RF_0RA---_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21282332). vm_cast_no_check (eq_refl (Some true)). Qed.
