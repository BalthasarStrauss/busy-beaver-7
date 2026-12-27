(* BSIM7_11287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186714169132289 ops=46821721 p=8 *)
Lemma bsim_11287_00 : halts (TM_from_str "1RB1RC_0RC0RC_1LD0RG_0LE---_0LG0RF_0LB1LE_1RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
