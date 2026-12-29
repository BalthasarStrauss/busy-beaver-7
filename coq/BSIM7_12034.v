(* BSIM7_12034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114143815794060 ops=32514933 p=10 *)
Lemma bsim_12034_00 : halts (TM_from_str "1RB1RF_1LC0RB_1LE0LD_1RC0RB_1RA0LE_0RG1RA_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32514949). vm_cast_no_check (eq_refl (Some true)). Qed.
