(* BSIM7_5304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83008097033 ops=33812416 p=12 *)
Lemma bsim_5304_00 : halts (TM_from_str "1RB1RC_0LC0RC_0RD1LB_1LE1RE_1RF1RG_1RD1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33812432). vm_cast_no_check (eq_refl (Some true)). Qed.
