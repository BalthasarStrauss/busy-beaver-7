(* BSIM7_10694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208700994929 ops=43988734 p=12 *)
Lemma bsim_10694_00 : halts (TM_from_str "1RB0RB_0RC1RE_1LD0LG_0LE---_1RA0LF_0LC1LE_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43988750). vm_cast_no_check (eq_refl (Some true)). Qed.
