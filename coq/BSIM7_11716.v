(* BSIM7_11716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53314744291850 ops=23130985 p=12 *)
Lemma bsim_11716_00 : halts (TM_from_str "1RB0LE_0RC1LG_1LC0RD_---1RA_0LA1LF_1LE0RA_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23131001). vm_cast_no_check (eq_refl (Some true)). Qed.
