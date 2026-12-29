(* BSIM7_5105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11167010696 ops=73321995 p=6 *)
Lemma bsim_5105_00 : halts (TM_from_str "1RB0RB_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 73322011). vm_cast_no_check (eq_refl (Some true)). Qed.
