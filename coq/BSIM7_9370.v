(* BSIM7_9370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284441729433 ops=42096248 p=8 *)
Lemma bsim_9370_00 : halts (TM_from_str "1RB1LA_1RC0RG_0LD---_1LF1LE_1LD0LB_1RG0RE_0RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42096264). vm_cast_no_check (eq_refl (Some true)). Qed.
