(* BSIM7_11001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965067925582 ops=46514925 p=8 *)
Lemma bsim_11001_00 : halts (TM_from_str "1RB0RC_0LA1LE_1LD0LC_1RE0LF_0RF0RD_1LC0RG_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46514941). vm_cast_no_check (eq_refl (Some true)). Qed.
