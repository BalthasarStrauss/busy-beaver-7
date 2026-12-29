(* BSIM7_919.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004687 ops=1567380 p=12 *)
Lemma bsim_919_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1RG_1LA1LE_0RA1RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004724 ops=1567380 p=12 *)
Lemma bsim_919_01 : halts (TM_from_str "1RB0LF_0RC1RG_0RD0RG_0LE1RD_1RF---_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004688 ops=1567380 p=12 *)
Lemma bsim_919_02 : halts (TM_from_str "1RB0LF_0RC1RG_0RD0RG_1LE1RD_0LF---_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
