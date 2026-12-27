(* BSIM7_2635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75987977258067 ops=33576856 p=12 *)
Lemma bsim_2635_00 : halts (TM_from_str "1RB1RA_0LC0RG_1RE0RD_1RC0LF_1LD1RA_1LD0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33576872). vm_cast_no_check (eq_refl (Some true)). Qed.
