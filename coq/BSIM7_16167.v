(* BSIM7_16167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67635471286581 ops=20422967 p=12 *)
Lemma bsim_16167_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1LA_0LE1LF_1RA0RF_1LC1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20422983). vm_cast_no_check (eq_refl (Some true)). Qed.
