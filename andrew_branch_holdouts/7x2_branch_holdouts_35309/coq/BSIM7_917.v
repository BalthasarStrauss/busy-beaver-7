(* BSIM7_917.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123123422035 ops=1552919 p=12 *)
Lemma bsim_917_00 : halts (TM_from_str "1RB0RA_0RC0LE_0LD---_1LE0LD_0LF0RF_1RA1LG_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1552935). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004687 ops=1567380 p=12 *)
Lemma bsim_917_01 : halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE0LA_1RB0LF_1LE1LF_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004687 ops=1567380 p=12 *)
Lemma bsim_917_02 : halts (TM_from_str "1RB---_0RC1RG_1RD0RG_1LE1LA_1RB0LF_1LE1LF_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
