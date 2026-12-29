(* BSIM7_390.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025923502 ops=706636 p=12 *)
Lemma bsim_390_00 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RE_1LE0RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706652). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269630212 ops=706636 p=12 *)
Lemma bsim_390_01 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RE_1RE0RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706652). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29408811559 ops=709669 p=12 *)
Lemma bsim_390_02 : halts (TM_from_str "1RB0RD_1RC1RF_1LD---_1RB1LE_1LD0LE_0RG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 709685). vm_cast_no_check (eq_refl (Some true)). Qed.
