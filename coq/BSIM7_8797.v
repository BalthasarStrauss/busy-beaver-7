(* BSIM7_8797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136976480817035 ops=40542134 p=12 *)
Lemma bsim_8797_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD0RC_1LA0RC_0LF---_0LD0LG_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40542150). vm_cast_no_check (eq_refl (Some true)). Qed.
