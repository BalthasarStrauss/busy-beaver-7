(* BSIM7_594.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194727347065 ops=56381870 p=12 *)
Lemma bsim_594_00 : halts (TM_from_str "1RB1RE_1LC0LG_0RD0LB_1RF1LE_1LD0LF_0RA1RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381886). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727331205 ops=56381870 p=12 *)
Lemma bsim_594_01 : halts (TM_from_str "1RB1RG_1LC1LE_1LD0LB_1RE1LG_---1RF_0RA1RF_1LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381886). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727346595 ops=56381872 p=12 *)
Lemma bsim_594_02 : halts (TM_from_str "1RB1RE_1LC1LG_0RD0LB_1RD1LE_1LD0LF_0RA1RF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381888). vm_cast_no_check (eq_refl (Some true)). Qed.
