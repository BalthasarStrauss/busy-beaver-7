(* BSIM7_660.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122461044 ops=1507562 p=12 *)
Lemma bsim_660_00 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461042 ops=1507562 p=12 *)
Lemma bsim_660_01 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461042 ops=1507562 p=12 *)
Lemma bsim_660_02 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
