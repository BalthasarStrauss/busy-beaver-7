(* BSIM7_2282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77780503882799 ops=31917017 p=12 *)
Lemma bsim_2282_00 : halts (TM_from_str "1RB0RA_0RC0LC_1LD1RF_1LE1LC_---1RF_1RA0LG_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31917033). vm_cast_no_check (eq_refl (Some true)). Qed.
