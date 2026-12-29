(* BSIM7_14587.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31864595212305 ops=22618185 p=12 *)
Lemma bsim_14587_00 : halts (TM_from_str "1RB1RA_0RC0RA_0RD0LE_1LE1RG_0LF1RE_1LC0LB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22618201). vm_cast_no_check (eq_refl (Some true)). Qed.
