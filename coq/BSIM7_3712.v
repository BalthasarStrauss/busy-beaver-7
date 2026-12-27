(* BSIM7_3712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98547254646332 ops=26784490 p=12 *)
Lemma bsim_3712_00 : halts (TM_from_str "1RB0RG_1RC1LA_1LD1LE_---0RE_1RG0LF_1LE0LC_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26784506). vm_cast_no_check (eq_refl (Some true)). Qed.
