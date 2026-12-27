(* BSIM7_4785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61335553021427 ops=24239537 p=12 *)
Lemma bsim_4785_00 : halts (TM_from_str "1RB1LG_1LC0RB_0LF1RD_---0RE_1LA0LE_0RA1LE_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24239553). vm_cast_no_check (eq_refl (Some true)). Qed.
