(* BSIM7_4397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5128927057361 ops=21135429 p=12 *)
Lemma bsim_4397_00 : halts (TM_from_str "1RB0LB_1RC0RA_0LD1LF_0LF0LE_1LD1LC_0RG0LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21135445). vm_cast_no_check (eq_refl (Some true)). Qed.
