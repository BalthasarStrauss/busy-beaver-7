(* BSIM7_031.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 31) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30459414570 ops=34518635 p=12 *)
Lemma bsim_031_00 : halts (TM_from_str "1RB1LC_0RC1LE_1RD1LC_1LA0RE_1LF1RE_1LG0LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34518651). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1170450786953 ops=34802810 p=6 *)
Lemma bsim_031_01 : halts (TM_from_str "1RB---_0LC1LG_1LE0RD_1LC0RE_1RF0LB_1LG1RD_1LB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34802826). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66068601675047 ops=34835457 p=12 *)
Lemma bsim_031_02 : halts (TM_from_str "1RB1LC_0LA1LE_1RD0LF_0LE0RD_1RC1LE_0LG0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34835473). vm_cast_no_check (eq_refl (Some true)). Qed.
