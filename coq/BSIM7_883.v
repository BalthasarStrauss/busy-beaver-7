(* BSIM7_883.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528632150031 ops=29471569 p=12 *)
Lemma bsim_883_00 : halts (TM_from_str "1RB0LE_1LC0RE_0LD0LC_1RE1RB_0LE1RF_1RG---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471585). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773915418125 ops=29471582 p=12 *)
Lemma bsim_883_01 : halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_0RD1LE_1LF---_0LG0LE_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471598). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47019107922089 ops=29575849 p=12 *)
Lemma bsim_883_02 : halts (TM_from_str "1RB1LE_1RC1RG_0RD1RC_1LE1RF_0LA0LE_1LC0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29575865). vm_cast_no_check (eq_refl (Some true)). Qed.
