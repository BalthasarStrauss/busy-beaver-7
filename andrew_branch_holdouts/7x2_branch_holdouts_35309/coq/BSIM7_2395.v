(* BSIM7_2395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149402217126 ops=15632172 p=5 *)
Lemma bsim_2395_00 : halts (TM_from_str "1RB1RG_0RC1RF_1LD1LE_1LE---_1RA0LE_1RD0RG_1RE0RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 15632188). vm_cast_no_check (eq_refl (Some true)). Qed.
