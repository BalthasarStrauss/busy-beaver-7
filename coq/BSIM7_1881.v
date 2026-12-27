(* BSIM7_1881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78341014492414 ops=27210067 p=10 *)
Lemma bsim_1881_00 : halts (TM_from_str "1RB0RG_0RC1RB_1RD1LA_1LE1RE_1RA1LF_1LC0LF_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27210083). vm_cast_no_check (eq_refl (Some true)). Qed.
