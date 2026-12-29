(* BSIM7_15404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53314713068504 ops=23130978 p=12 *)
Lemma bsim_15404_00 : halts (TM_from_str "1RB1RA_1LB0RC_---1RD_1RE0LF_0RB1LA_0LD1LG_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23130994). vm_cast_no_check (eq_refl (Some true)). Qed.
