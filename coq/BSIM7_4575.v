(* BSIM7_4575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121359214260854 ops=28116235 p=7 *)
Lemma bsim_4575_00 : halts (TM_from_str "1RB0LF_1LC0RB_1LD0RC_0LE1LA_0RA0LC_0LD0LG_1LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28116251). vm_cast_no_check (eq_refl (Some true)). Qed.
