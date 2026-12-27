(* BSIM7_1957.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1957) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33635146486530 ops=28243403 p=8 *)
Lemma bsim_1957_00 : halts (TM_from_str "1RB1LE_1RC1LA_1RD0RC_1RE0RG_1RF0LE_1LB0RA_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28243419). vm_cast_no_check (eq_refl (Some true)). Qed.
