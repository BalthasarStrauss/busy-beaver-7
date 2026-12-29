(* BSIM7_11514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53370489043878 ops=23513710 p=12 *)
Lemma bsim_11514_00 : halts (TM_from_str "1RB0RA_1RC0RD_1LD1RA_1LG0LE_0LF1LE_0LC1LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23513726). vm_cast_no_check (eq_refl (Some true)). Qed.
