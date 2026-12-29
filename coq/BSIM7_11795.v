(* BSIM7_11795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9746443368301 ops=24266814 p=8 *)
Lemma bsim_11795_00 : halts (TM_from_str "1RB---_1LC0RA_0LF1RD_0RG0RE_1RC0LF_0LE1LE_0RB1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24266830). vm_cast_no_check (eq_refl (Some true)). Qed.
