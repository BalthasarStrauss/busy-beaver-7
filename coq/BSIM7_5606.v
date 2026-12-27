(* BSIM7_5606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22822907569276 ops=30581665 p=12 *)
Lemma bsim_5606_00 : halts (TM_from_str "1RB0RA_1RC1RG_1LD0RA_0LF0LE_0LC1LE_1LG0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30581681). vm_cast_no_check (eq_refl (Some true)). Qed.
