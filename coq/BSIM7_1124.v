(* BSIM7_1124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43245763950 ops=21108296 p=12 *)
Lemma bsim_1124_00 : halts (TM_from_str "1RB1RF_1RC1LB_0RD1RE_1LD0LB_1LC0RA_0RG0RD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108312). vm_cast_no_check (eq_refl (Some true)). Qed.
