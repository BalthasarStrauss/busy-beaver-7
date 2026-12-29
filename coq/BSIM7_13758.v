(* BSIM7_13758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921231359 ops=21211789 p=12 *)
Lemma bsim_13758_00 : halts (TM_from_str "1RB1RE_0LC1RF_---1LD_0LE0LF_0RA1LG_1RB1RE_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
