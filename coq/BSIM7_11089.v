(* BSIM7_11089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93686748663 ops=30861300 p=12 *)
Lemma bsim_11089_00 : halts (TM_from_str "1RB0LC_1RC0RA_1LD0RD_1RF1LE_0RA0LB_0LF0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30861316). vm_cast_no_check (eq_refl (Some true)). Qed.
