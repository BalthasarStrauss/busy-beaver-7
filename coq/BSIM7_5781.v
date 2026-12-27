(* BSIM7_5781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197094339407240 ops=26784490 p=12 *)
Lemma bsim_5781_00 : halts (TM_from_str "1RB0RG_1RC1LA_1LD1LF_---1RE_1RC0LC_1RG0LE_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26784506). vm_cast_no_check (eq_refl (Some true)). Qed.
