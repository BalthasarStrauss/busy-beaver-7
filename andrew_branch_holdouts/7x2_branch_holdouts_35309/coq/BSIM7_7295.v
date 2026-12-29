(* BSIM7_7295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6090070042800500 ops=269989911 p=12 *)
Lemma bsim_7295_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 269989927). vm_cast_no_check (eq_refl (Some true)). Qed.
