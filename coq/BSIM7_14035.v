(* BSIM7_14035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760901895389 ops=20306528 p=12 *)
Lemma bsim_14035_00 : halts (TM_from_str "1RB---_1RC1RB_0RD1RF_0LE1RD_0LC0RA_1LG0RA_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
