(* BSIM7_14279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7026096138789 ops=24812218 p=8 *)
Lemma bsim_14279_00 : halts (TM_from_str "1RB1LC_1LA1RF_1RD1LG_---1RE_1RB1LE_1RB0RB_0LC0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24812234). vm_cast_no_check (eq_refl (Some true)). Qed.
