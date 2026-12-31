(* BSIM7_15705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86922201432408 ops=27145245 p=12 *)
Lemma bsim_15705_00 : halts (TM_from_str "1RB1LE_1LC0LF_1RG0RD_---1RE_1RF0LE_1RC1RA_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27145261). vm_cast_no_check (eq_refl (Some true)). Qed.
