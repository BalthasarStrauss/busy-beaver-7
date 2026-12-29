(* BSIM7_11562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1906941504536 ops=30687273 p=12 *)
Lemma bsim_11562_00 : halts (TM_from_str "1RB---_0RC1RB_1RD0RA_1LE0LB_1LF0LE_1LG0LF_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30687289). vm_cast_no_check (eq_refl (Some true)). Qed.
