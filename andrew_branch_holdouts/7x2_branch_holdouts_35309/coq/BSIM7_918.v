(* BSIM7_918.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004687 ops=1567380 p=12 *)
Lemma bsim_918_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0LG_1LA1LE_0RA1RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004687 ops=1567380 p=12 *)
Lemma bsim_918_01 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004687 ops=1567380 p=12 *)
Lemma bsim_918_02 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
