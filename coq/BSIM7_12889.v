(* BSIM7_12889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222906589166672 ops=35761346 p=12 *)
Lemma bsim_12889_00 : halts (TM_from_str "1RB0RG_0LB1RC_1RD0RA_1RE0RF_1LF---_0LD1LG_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35761362). vm_cast_no_check (eq_refl (Some true)). Qed.
