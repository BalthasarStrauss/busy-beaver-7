(* BSIM7_15647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7290704886512 ops=27004126 p=12 *)
Lemma bsim_15647_00 : halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1LE0RA_0RA0LF_0LE0LG_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27004142). vm_cast_no_check (eq_refl (Some true)). Qed.
