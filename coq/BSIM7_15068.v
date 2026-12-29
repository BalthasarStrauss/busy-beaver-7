(* BSIM7_15068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24337560878980 ops=25442446 p=8 *)
Lemma bsim_15068_00 : halts (TM_from_str "1RB---_1RC0LG_1RD1RG_1LE1RC_1LF0LE_1RF0RB_0LF1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25442462). vm_cast_no_check (eq_refl (Some true)). Qed.
