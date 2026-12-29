(* BSIM7_14136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53774061436669 ops=20630859 p=10 *)
Lemma bsim_14136_00 : halts (TM_from_str "1RB---_0RC1LG_1RD0LF_1RE0RF_1RF0RB_1LB0RA_0LB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20630875). vm_cast_no_check (eq_refl (Some true)). Qed.
