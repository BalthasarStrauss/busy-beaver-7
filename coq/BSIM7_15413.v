(* BSIM7_15413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48646154562 ops=23653527 p=12 *)
Lemma bsim_15413_00 : halts (TM_from_str "1RB1LG_0LC0RD_---1LA_0LE1RA_1RF1RB_1RD1RA_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.
