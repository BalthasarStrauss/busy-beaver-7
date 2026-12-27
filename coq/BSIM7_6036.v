(* BSIM7_6036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41109411666707 ops=37170767 p=12 *)
Lemma bsim_6036_00 : halts (TM_from_str "1RB---_0RC1LG_1RD0RA_1LE1RB_1LF0LE_0LB0LE_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37170783). vm_cast_no_check (eq_refl (Some true)). Qed.
