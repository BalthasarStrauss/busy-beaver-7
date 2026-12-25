(* BSIM7_496.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173044812571754 ops=79439843 p=12 *)
Lemma bsim_496_00 : halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE0LC_1RB0RA_0RE1RE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79439859). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=103101345651595 ops=84392283 p=7 *)
Lemma bsim_496_01 : halts (TM_from_str "1RB1RA_1RC0LG_0RD1RA_1LE0RE_1LF0RG_---1LB_1RD0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 84392299). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=501964595391895 ops=84990720 p=12 *)
Lemma bsim_496_02 : halts (TM_from_str "1RB1LG_1LC1RF_1LE0LD_1LB---_1LA1LA_1LC0RB_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84990736). vm_cast_no_check (eq_refl (Some true)). Qed.
