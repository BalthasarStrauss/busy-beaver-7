(* BSIM7_14380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46726828924 ops=24958902 p=12 *)
Lemma bsim_14380_00 : halts (TM_from_str "1RB1RF_0RC1LG_1LD1RB_1LE1RB_1RA0LB_1RA0RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24958918). vm_cast_no_check (eq_refl (Some true)). Qed.
