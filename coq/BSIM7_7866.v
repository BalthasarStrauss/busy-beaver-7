(* BSIM7_7866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176830437638520 ops=32758944 p=12 *)
Lemma bsim_7866_00 : halts (TM_from_str "1RB0RE_1RC1RG_1RD0RF_1RE0RA_1LC0LE_0RD0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32758960). vm_cast_no_check (eq_refl (Some true)). Qed.
