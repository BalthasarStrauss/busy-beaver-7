(* BSIM7_9114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72266568423 ops=26166416 p=12 *)
Lemma bsim_9114_00 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0RG_1RE0RB_---1RA_0RB1LA_1RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
