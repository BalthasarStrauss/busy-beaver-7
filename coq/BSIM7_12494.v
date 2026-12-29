(* BSIM7_12494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70065207555275 ops=28447112 p=12 *)
Lemma bsim_12494_00 : halts (TM_from_str "1RB0LA_0RC---_1LD1LE_0LC1LA_1RE1RF_1RG0RG_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28447128). vm_cast_no_check (eq_refl (Some true)). Qed.
