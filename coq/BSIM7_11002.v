(* BSIM7_11002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965049572066 ops=46514925 p=8 *)
Lemma bsim_11002_00 : halts (TM_from_str "1RB0RC_0RC1LA_1RD0LE_0RE0RC_1LF0RG_1LC0LF_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.
