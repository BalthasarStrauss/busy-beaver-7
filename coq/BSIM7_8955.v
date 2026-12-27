(* BSIM7_8955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044162 ops=41202548 p=12 *)
Lemma bsim_8955_00 : halts (TM_from_str "1RB---_1RC0RG_1LD1LC_1RE0LC_1RA1RF_0RD1RG_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41202564). vm_cast_no_check (eq_refl (Some true)). Qed.
