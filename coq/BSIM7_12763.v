(* BSIM7_12763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162503321138483 ops=39344176 p=12 *)
Lemma bsim_12763_00 : halts (TM_from_str "1RB1RG_1RC0RD_1LD0LC_1RE0LC_1LF0RA_0RC1RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39344192). vm_cast_no_check (eq_refl (Some true)). Qed.
