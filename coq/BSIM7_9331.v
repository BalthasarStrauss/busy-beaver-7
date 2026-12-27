(* BSIM7_9331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70393900121987 ops=41837407 p=12 *)
Lemma bsim_9331_00 : halts (TM_from_str "1RB0RE_1RC1RC_1LD0LC_1RA0LC_1RF0RG_0RD0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41837423). vm_cast_no_check (eq_refl (Some true)). Qed.
