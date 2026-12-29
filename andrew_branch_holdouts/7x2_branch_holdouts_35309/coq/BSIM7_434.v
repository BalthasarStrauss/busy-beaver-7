(* BSIM7_434.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527167037 ops=807208 p=12 *)
Lemma bsim_434_00 : halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1RE_1LA0LE_0RE0RG_0RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527167037 ops=807208 p=12 *)
Lemma bsim_434_01 : halts (TM_from_str "1RB0LE_1RC0RA_0LD1RF_---1RE_1LA0LE_0RE0RG_0RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51526859611 ops=807208 p=12 *)
Lemma bsim_434_02 : halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA0LE_0RE0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.
