(* BSIM7_11389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188592323370 ops=47220599 p=12 *)
Lemma bsim_11389_00 : halts (TM_from_str "1RB1RC_1LC1LG_1LD0RA_1LE0LC_1RF0LB_1RG0RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47220615). vm_cast_no_check (eq_refl (Some true)). Qed.
