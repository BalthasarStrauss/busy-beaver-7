(* BSIM7_11780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1203608371769 ops=22591676 p=12 *)
Lemma bsim_11780_00 : halts (TM_from_str "1RB0RE_1RC1LG_1RD0RC_1RE0RA_1LA1LF_0LE0LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22591692). vm_cast_no_check (eq_refl (Some true)). Qed.
