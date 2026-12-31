(* BSIM7_18657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149701212730372 ops=20306528 p=12 *)
Lemma bsim_18657_00 : halts (TM_from_str "1RB1RG_1RC1RB_0RD1LA_0LE1RD_1LF0RA_0RC0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
