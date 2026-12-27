(* BSIM7_2601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35032598001410 ops=29072768 p=12 *)
Lemma bsim_2601_00 : halts (TM_from_str "1RB0RA_0LC1RC_---1RD_0LE1RA_1RC0RF_1LG1LF_1LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29072784). vm_cast_no_check (eq_refl (Some true)). Qed.
