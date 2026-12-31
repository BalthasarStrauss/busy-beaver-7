(* BSIM7_16091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26391699483903 ops=20128581 p=12 *)
Lemma bsim_16091_00 : halts (TM_from_str "1RB0RB_1RC1RB_1LD0RA_0RA0LE_---1LF_1LG1LG_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20128597). vm_cast_no_check (eq_refl (Some true)). Qed.
