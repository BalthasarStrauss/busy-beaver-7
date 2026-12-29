(* BSIM7_11880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516774 ops=31709378 p=7 *)
Lemma bsim_11880_00 : halts (TM_from_str "1RB1LE_0RC0RF_1RD0LC_1LA0RG_0LB1RC_1RD---_0RE1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31709394). vm_cast_no_check (eq_refl (Some true)). Qed.
