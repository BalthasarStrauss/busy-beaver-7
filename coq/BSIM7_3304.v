(* BSIM7_3304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61528678120014 ops=37942932 p=12 *)
Lemma bsim_3304_00 : halts (TM_from_str "1RB1RD_1RC0RG_1LD1LE_1RB0LC_1LF1LG_0RD---_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37942948). vm_cast_no_check (eq_refl (Some true)). Qed.
