(* BSIM7_316.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004689 ops=1567380 p=12 *)
Lemma bsim_316_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004689 ops=1567380 p=12 *)
Lemma bsim_316_01 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004688 ops=1567380 p=12 *)
Lemma bsim_316_02 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
