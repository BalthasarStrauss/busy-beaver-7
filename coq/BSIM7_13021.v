(* BSIM7_13021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30552467802759 ops=27877807 p=12 *)
Lemma bsim_13021_00 : halts (TM_from_str "1RB0LC_1RC1RE_1LD0RB_1LA0LC_1RF1LF_0RG0LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27877823). vm_cast_no_check (eq_refl (Some true)). Qed.
