(* BSIM7_13434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41109411666707 ops=37170767 p=12 *)
Lemma bsim_13434_00 : halts (TM_from_str "1RB1RA_0RC1LA_1RD0RG_1LE1RB_0LB0LF_1LE0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37170783). vm_cast_no_check (eq_refl (Some true)). Qed.
