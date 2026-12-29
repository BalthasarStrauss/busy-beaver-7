(* BSIM7_7633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65512977847804 ops=442615962 p=12 *)
Lemma bsim_7633_00 : halts (TM_from_str "1RB0RF_1RC1RG_0RD1LD_1RE1RF_1LC0LE_0RB0RA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 442615978). vm_cast_no_check (eq_refl (Some true)). Qed.
