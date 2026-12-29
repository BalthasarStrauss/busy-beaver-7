(* BSIM7_4954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638271060011 ops=68814843 p=12 *)
Lemma bsim_4954_00 : halts (TM_from_str "1RB1RF_1RC1LE_1LD0RA_0LC1RB_---0LF_1RG0LF_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814859). vm_cast_no_check (eq_refl (Some true)). Qed.
