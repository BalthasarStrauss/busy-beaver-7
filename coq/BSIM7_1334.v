(* BSIM7_1334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37714589547 ops=21141689 p=12 *)
Lemma bsim_1334_00 : halts (TM_from_str "1RB0LC_1LA---_0LD1RF_1LE1LG_1LF0LB_0LG0RC_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21141705). vm_cast_no_check (eq_refl (Some true)). Qed.
