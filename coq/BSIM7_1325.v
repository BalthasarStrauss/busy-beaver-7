(* BSIM7_1325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245954160205 ops=20306528 p=12 *)
Lemma bsim_1325_00 : halts (TM_from_str "1RB1RA_0LC1RE_0RD1RC_0LE1RD_1LF0RG_1RG0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
