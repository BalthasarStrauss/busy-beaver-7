(* BSIM7_2187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2963940864179 ops=30852617 p=11 *)
Lemma bsim_2187_00 : halts (TM_from_str "1RB1LC_1LC0RB_0LF1LD_1LE1RB_1LA0RE_1LD0LG_1LF---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 30852633). vm_cast_no_check (eq_refl (Some true)). Qed.
