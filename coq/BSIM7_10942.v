(* BSIM7_10942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84319959778763 ops=46217885 p=12 *)
Lemma bsim_10942_00 : halts (TM_from_str "1RB1RE_0LC1LF_1LD1LB_0LE0LG_1RA0RE_0LC0RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46217901). vm_cast_no_check (eq_refl (Some true)). Qed.
