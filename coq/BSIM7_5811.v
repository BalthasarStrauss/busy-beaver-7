(* BSIM7_5811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2022880942054 ops=30769051 p=6 *)
Lemma bsim_5811_00 : halts (TM_from_str "1RB1RA_1RC0LE_1RD0RF_1LB---_1LB1LE_1RG0RG_1RA1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30769067). vm_cast_no_check (eq_refl (Some true)). Qed.
