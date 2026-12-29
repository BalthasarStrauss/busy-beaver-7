(* BSIM7_14926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031472 ops=20306528 p=12 *)
Lemma bsim_14926_00 : halts (TM_from_str "1RB0LF_1RC1RB_0RD1RE_0LE1RD_1LF0RA_---1LG_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
