(* BSIM7_17101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622681749439 ops=23646371 p=12 *)
Lemma bsim_17101_00 : halts (TM_from_str "1RB1LG_1RC1RF_1RD0LG_0RE0RA_1LF---_1RA1RA_0RG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646387). vm_cast_no_check (eq_refl (Some true)). Qed.
