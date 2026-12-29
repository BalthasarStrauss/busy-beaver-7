(* BSIM7_11661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429394439035 ops=47496751 p=12 *)
Lemma bsim_11661_00 : halts (TM_from_str "1RB---_0LC0RD_1LF1LA_1RE0LB_0RC1RD_0LG0LF_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496767). vm_cast_no_check (eq_refl (Some true)). Qed.
