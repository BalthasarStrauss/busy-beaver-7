(* BSIM7_433.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527167037 ops=807208 p=12 *)
Lemma bsim_433_00 : halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1RE_1LA0LE_0RE0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527167038 ops=807208 p=12 *)
Lemma bsim_433_01 : halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1RE_1LA0LE_0RE0RG_0RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527167037 ops=807208 p=12 *)
Lemma bsim_433_02 : halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1RE_1LA0LE_0RE0RG_0RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.
