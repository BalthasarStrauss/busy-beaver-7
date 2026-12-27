(* BSIM7_9762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91611567458 ops=42822032 p=12 *)
Lemma bsim_9762_00 : halts (TM_from_str "1RB0RE_0LC1RA_1LD1LB_1RB1LF_1RC1RF_1LD1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42822048). vm_cast_no_check (eq_refl (Some true)). Qed.
