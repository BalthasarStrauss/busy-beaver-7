(* BSIM7_530.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43929667023 ops=1066127 p=12 *)
Lemma bsim_530_00 : halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0RG_0RC1LD_1RC0LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1066143). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43929667022 ops=1066127 p=12 *)
Lemma bsim_530_01 : halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0RG_0RC1LD_1RC0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1066143). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43929667022 ops=1066127 p=12 *)
Lemma bsim_530_02 : halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0RG_0RC1LD_1RC1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1066143). vm_cast_no_check (eq_refl (Some true)). Qed.
