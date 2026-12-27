(* BSIM7_1785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54220988194 ops=26166763 p=12 *)
Lemma bsim_1785_00 : halts (TM_from_str "1RB0LG_1RC1RA_1RD1LA_0LE0RG_0LC1LF_---1LG_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166779). vm_cast_no_check (eq_refl (Some true)). Qed.
