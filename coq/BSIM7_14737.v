(* BSIM7_14737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72078788898622 ops=25868626 p=12 *)
Lemma bsim_14737_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RA0RG_---1RD_1RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25868642). vm_cast_no_check (eq_refl (Some true)). Qed.
