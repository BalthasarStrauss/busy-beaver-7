(* BSIM7_4139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26306378075234 ops=35557316 p=12 *)
Lemma bsim_4139_00 : halts (TM_from_str "1RB1RF_1RC1LB_1LD1LF_1RE1RD_1RF0RD_1LG0LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35557332). vm_cast_no_check (eq_refl (Some true)). Qed.
