(* BSIM7_8883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20446415624051 ops=40921163 p=12 *)
Lemma bsim_8883_00 : halts (TM_from_str "1RB0LA_1RC0RC_1LD1RF_1RF0LE_1LD1LE_0RG0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40921179). vm_cast_no_check (eq_refl (Some true)). Qed.
