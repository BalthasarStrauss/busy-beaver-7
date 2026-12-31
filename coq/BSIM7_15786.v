(* BSIM7_15786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43191183226365 ops=22723263 p=7 *)
Lemma bsim_15786_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD0RG_0LE---_1LF1LE_0RB0LE_1LD1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22723279). vm_cast_no_check (eq_refl (Some true)). Qed.
