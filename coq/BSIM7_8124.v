(* BSIM7_8124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=346170752521677 ops=35939692 p=8 *)
Lemma bsim_8124_00 : halts (TM_from_str "1RB0LE_0LC0RF_---0RD_0LE0LG_1LA1RF_1LD1RA_1LE1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35939708). vm_cast_no_check (eq_refl (Some true)). Qed.
