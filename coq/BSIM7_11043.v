(* BSIM7_11043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35260095290 ops=23630729 p=12 *)
Lemma bsim_11043_00 : halts (TM_from_str "1RB0LE_1RC1RE_0RD---_0RE1RD_1LF0RA_0LG0LB_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23630745). vm_cast_no_check (eq_refl (Some true)). Qed.
