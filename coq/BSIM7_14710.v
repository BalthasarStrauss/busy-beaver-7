(* BSIM7_14710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52605578142 ops=25633862 p=12 *)
Lemma bsim_14710_00 : halts (TM_from_str "1RB0RE_0RC1RG_0LD1LE_1LC0LG_1RF1LE_---1RB_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
