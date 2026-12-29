(* BSIM7_14133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49067290751 ops=20388993 p=12 *)
Lemma bsim_14133_00 : halts (TM_from_str "1RB1LG_1RC1RF_0LD1RE_---1LE_1LA0LB_0RB0RE_0LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20389009). vm_cast_no_check (eq_refl (Some true)). Qed.
