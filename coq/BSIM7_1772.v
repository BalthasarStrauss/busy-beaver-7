(* BSIM7_1772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15876164190641 ops=26027581 p=12 *)
Lemma bsim_1772_00 : halts (TM_from_str "1RB---_1LC0LC_1LD1LB_0RE0LB_0RF1RE_1RG0RB_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26027597). vm_cast_no_check (eq_refl (Some true)). Qed.
