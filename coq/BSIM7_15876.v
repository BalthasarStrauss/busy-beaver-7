(* BSIM7_15876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18998455297758 ops=23532664 p=11 *)
Lemma bsim_15876_00 : halts (TM_from_str "1RB1RA_1RC0RB_0RD0LE_1LE1RF_1LC1LE_1RG0RA_---1LF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23532680). vm_cast_no_check (eq_refl (Some true)). Qed.
