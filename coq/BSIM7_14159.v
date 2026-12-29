(* BSIM7_14159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104238629981537 ops=24091683 p=12 *)
Lemma bsim_14159_00 : halts (TM_from_str "1RB0LA_1RC1RE_1LD1RF_1LA0LE_---0RC_1RA0RG_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24091699). vm_cast_no_check (eq_refl (Some true)). Qed.
