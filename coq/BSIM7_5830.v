(* BSIM7_5830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137455766093 ops=34091311 p=12 *)
Lemma bsim_5830_00 : halts (TM_from_str "1RB1RF_1LC1RC_1LD0RB_0LE1LC_0RF1LE_1RA0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34091327). vm_cast_no_check (eq_refl (Some true)). Qed.
