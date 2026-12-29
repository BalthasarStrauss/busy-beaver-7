(* BSIM7_935.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114747168445 ops=1627066 p=12 *)
Lemma bsim_935_00 : halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE0RB_1LC0RF_1RG1RA_1RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627082). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114747168439 ops=1627066 p=12 *)
Lemma bsim_935_01 : halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE1RD_1LC0RF_1RG1RA_1RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627082). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=132444431373 ops=1627148 p=12 *)
Lemma bsim_935_02 : halts (TM_from_str "1RB0RA_1RC1RD_0LD0LC_1RE1LC_1RF0RD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627164). vm_cast_no_check (eq_refl (Some true)). Qed.
