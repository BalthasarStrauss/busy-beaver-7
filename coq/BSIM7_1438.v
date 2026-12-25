(* BSIM7_1438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9891222640941 ops=23478164 p=9 *)
Lemma bsim_1438_00 : halts (TM_from_str "1RB1RF_0LC0RB_1LF0RD_0LE---_0LB1LE_1RA0RG_1RC1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23478180). vm_cast_no_check (eq_refl (Some true)). Qed.
