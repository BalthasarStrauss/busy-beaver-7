(* BSIM7_15735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50227314863275 ops=27274644 p=12 *)
Lemma bsim_15735_00 : halts (TM_from_str "1RB1LB_1LC1RE_1RD0LC_1LB1RF_1RG0RD_1RA0RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27274660). vm_cast_no_check (eq_refl (Some true)). Qed.
