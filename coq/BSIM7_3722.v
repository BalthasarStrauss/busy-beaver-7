(* BSIM7_3722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1425839596546 ops=27786392 p=4 *)
Lemma bsim_3722_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1RC_0LG0LE_0LC0RA_1RE0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27786408). vm_cast_no_check (eq_refl (Some true)). Qed.
