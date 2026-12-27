(* BSIM7_5967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16904423590151 ops=27901784 p=8 *)
Lemma bsim_5967_00 : halts (TM_from_str "1RB0RF_0RC1RG_0LC0RD_1LE1RC_1RA0LE_1LD1RF_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27901800). vm_cast_no_check (eq_refl (Some true)). Qed.
