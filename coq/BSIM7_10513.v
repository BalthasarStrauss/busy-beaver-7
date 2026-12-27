(* BSIM7_10513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163558279252 ops=44784533 p=12 *)
Lemma bsim_10513_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD0RA_1LE1RG_0LA0LF_1LC0RB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44784549). vm_cast_no_check (eq_refl (Some true)). Qed.
