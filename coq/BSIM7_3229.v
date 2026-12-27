(* BSIM7_3229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147820781121530 ops=26784490 p=12 *)
Lemma bsim_3229_00 : halts (TM_from_str "1RB0RG_1RC1LA_0LD1LE_---1LE_1RG0LF_1RC0LC_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26784506). vm_cast_no_check (eq_refl (Some true)). Qed.
