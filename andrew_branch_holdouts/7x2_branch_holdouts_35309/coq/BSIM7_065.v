(* BSIM7_065.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 65) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16116796749 ops=354352 p=12 *)
Lemma bsim_065_00 : halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1RF0LC_0LD1RA_0RG1RF_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354368). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16116796749 ops=354352 p=12 *)
Lemma bsim_065_01 : halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1RF0LC_0LD1RA_0RG1RF_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354368). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16116796750 ops=354352 p=12 *)
Lemma bsim_065_02 : halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RG1RF_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354368). vm_cast_no_check (eq_refl (Some true)). Qed.
