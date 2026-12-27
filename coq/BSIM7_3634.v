(* BSIM7_3634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32947728408 ops=39913622 p=12 *)
Lemma bsim_3634_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LE1RA_0LC1RG_0RF0LB_1RB0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39913638). vm_cast_no_check (eq_refl (Some true)). Qed.
