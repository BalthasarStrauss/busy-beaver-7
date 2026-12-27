(* BSIM7_11462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164125688353370 ops=47445671 p=7 *)
Lemma bsim_11462_00 : halts (TM_from_str "1RB0LD_1RC1RF_0LD0RB_0LE1LA_1LB1LC_1RC1LG_---0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 47445687). vm_cast_no_check (eq_refl (Some true)). Qed.
