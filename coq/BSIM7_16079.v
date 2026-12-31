(* BSIM7_16079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22911499559516 ops=20029089 p=12 *)
Lemma bsim_16079_00 : halts (TM_from_str "1RB1RA_0RC1RE_1LD1RG_0LE1LF_1RF1LC_1RC0LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20029105). vm_cast_no_check (eq_refl (Some true)). Qed.
