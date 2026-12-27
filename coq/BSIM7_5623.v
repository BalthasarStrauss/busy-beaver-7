(* BSIM7_5623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112116592633 ops=32446059 p=12 *)
Lemma bsim_5623_00 : halts (TM_from_str "1RB1LA_1LC1RF_1RE1RD_1LE0RE_0LC0LA_1RG0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32446075). vm_cast_no_check (eq_refl (Some true)). Qed.
