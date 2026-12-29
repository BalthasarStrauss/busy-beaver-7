(* BSIM7_12927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106408708048 ops=41384087 p=8 *)
Lemma bsim_12927_00 : halts (TM_from_str "1RB0RF_0LC0RC_1LD1LB_1RE0RG_1RA1RE_1LC1RD_---0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384103). vm_cast_no_check (eq_refl (Some true)). Qed.
