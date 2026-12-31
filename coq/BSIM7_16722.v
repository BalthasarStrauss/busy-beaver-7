(* BSIM7_16722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443596 ops=20306528 p=12 *)
Lemma bsim_16722_00 : halts (TM_from_str "1RB0LF_1RC1RB_0RD1RE_0LE1RD_1LA0RA_---0LG_0RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
