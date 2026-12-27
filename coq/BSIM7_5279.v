(* BSIM7_5279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51360653570947 ops=31626444 p=12 *)
Lemma bsim_5279_00 : halts (TM_from_str "1RB0RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_1LG0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31626460). vm_cast_no_check (eq_refl (Some true)). Qed.
