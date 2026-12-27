(* BSIM7_11427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120653804670516 ops=47328302 p=12 *)
Lemma bsim_11427_00 : halts (TM_from_str "1RB1LF_0RC1RG_1RD0LA_1RE0RD_1LC1RB_0LC1RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47328318). vm_cast_no_check (eq_refl (Some true)). Qed.
