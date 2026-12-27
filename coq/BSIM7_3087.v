(* BSIM7_3087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84281774467438 ops=36954899 p=12 *)
Lemma bsim_3087_00 : halts (TM_from_str "1RB0RE_1LC0LC_1LD1LC_0RE1LA_1RF1RA_0RC1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36954915). vm_cast_no_check (eq_refl (Some true)). Qed.
