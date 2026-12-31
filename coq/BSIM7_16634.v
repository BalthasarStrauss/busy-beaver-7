(* BSIM7_16634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27561719247858 ops=22529024 p=7 *)
Lemma bsim_16634_00 : halts (TM_from_str "1RB0RD_0RC1RA_1LD1LC_1RE0LC_---1RF_1RG0RB_1RC1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22529040). vm_cast_no_check (eq_refl (Some true)). Qed.
