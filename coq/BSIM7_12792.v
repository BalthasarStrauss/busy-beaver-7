(* BSIM7_12792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24987785779420 ops=22866982 p=7 *)
Lemma bsim_12792_00 : halts (TM_from_str "1RB0LA_0RC---_0RD0RG_1RE0LF_1LF1RF_0LG0LE_1RA0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22866998). vm_cast_no_check (eq_refl (Some true)). Qed.
