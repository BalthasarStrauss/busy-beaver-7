(* BSIM7_6071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72770669519 ops=37495208 p=12 *)
Lemma bsim_6071_00 : halts (TM_from_str "1RB1RG_1RC1RA_1LD0RB_---0LE_0LC0LF_1RF1LC_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37495224). vm_cast_no_check (eq_refl (Some true)). Qed.
