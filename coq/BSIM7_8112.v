(* BSIM7_8112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737639355884 ops=35791281 p=12 *)
Lemma bsim_8112_00 : halts (TM_from_str "1RB0RF_1RC0RC_0RD1RA_1RE1RG_1LF0LE_1RA0LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35791297). vm_cast_no_check (eq_refl (Some true)). Qed.
