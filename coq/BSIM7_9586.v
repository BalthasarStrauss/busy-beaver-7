(* BSIM7_9586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13230612689802 ops=22118127 p=12 *)
Lemma bsim_9586_00 : halts (TM_from_str "1RB0LG_0RC0RB_0LD1LA_1LE1RD_0LF1LC_1LB0LA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22118143). vm_cast_no_check (eq_refl (Some true)). Qed.
