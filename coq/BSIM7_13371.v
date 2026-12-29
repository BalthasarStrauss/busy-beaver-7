(* BSIM7_13371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102577284720547 ops=28309034 p=12 *)
Lemma bsim_13371_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD0LC_1RA1LE_0LF0LB_1RF1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309050). vm_cast_no_check (eq_refl (Some true)). Qed.
