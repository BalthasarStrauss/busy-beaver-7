(* BSIM7_10068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23708874963979 ops=21415870 p=10 *)
Lemma bsim_10068_00 : halts (TM_from_str "1RB0LC_0RC1RD_1LA1RE_1RC---_0RF1LF_1RB0LG_1LF0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
