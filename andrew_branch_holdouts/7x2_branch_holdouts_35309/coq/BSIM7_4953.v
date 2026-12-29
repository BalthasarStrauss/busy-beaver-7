(* BSIM7_4953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638271060007 ops=68814843 p=12 *)
Lemma bsim_4953_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814859). vm_cast_no_check (eq_refl (Some true)). Qed.
