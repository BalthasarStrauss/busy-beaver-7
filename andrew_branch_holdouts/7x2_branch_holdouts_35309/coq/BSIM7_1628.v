(* BSIM7_1628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=561858296190 ops=3785352 p=12 *)
Lemma bsim_1628_00 : halts (TM_from_str "1RB0LE_1RC1RF_0RD0LG_1RE0RC_1LA1LE_1RB0RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3785368). vm_cast_no_check (eq_refl (Some true)). Qed.
