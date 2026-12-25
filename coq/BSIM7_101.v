(* BSIM7_101.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100918210358208 ops=42300462 p=12 *)
Lemma bsim_101_00 : halts (TM_from_str "1RB1RG_1RC---_1RD0RA_1LE0LE_0LF1LD_1RB1RC_1RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42300478). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101572000757785 ops=43740793 p=12 *)
Lemma bsim_101_01 : halts (TM_from_str "1RB0LB_1LC0LE_1LA1LD_1LC0RB_0RG1RF_0RE0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740809). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=242443558062195 ops=48234505 p=12 *)
Lemma bsim_101_02 : halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1RA1LC_1RD0RB_1RG1RE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48234521). vm_cast_no_check (eq_refl (Some true)). Qed.
