(* BSIM7_925.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004759 ops=1567382 p=12 *)
Lemma bsim_925_00 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE0LE_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567398). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004760 ops=1567382 p=12 *)
Lemma bsim_925_01 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE0RD_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567398). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004761 ops=1567382 p=12 *)
Lemma bsim_925_02 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE1LD_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567398). vm_cast_no_check (eq_refl (Some true)). Qed.
