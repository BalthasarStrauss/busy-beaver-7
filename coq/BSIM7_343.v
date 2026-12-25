(* BSIM7_343.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38356079459718 ops=27400319 p=8 *)
Lemma bsim_343_00 : halts (TM_from_str "1RB1LA_0RC0RE_1RD0LE_1LA1RF_1LC0LE_0RA1RG_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27400335). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=73663252214500 ops=40332979 p=12 *)
Lemma bsim_343_01 : halts (TM_from_str "1RB---_1LC0LF_1RF1LD_0LE0LA_0LC1RB_1LB0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40332995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=256440905355 ops=48330817 p=12 *)
Lemma bsim_343_02 : halts (TM_from_str "1RB1LG_0RC1RE_1LD0RG_1LE1LC_0LA0LF_1LA---_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48330833). vm_cast_no_check (eq_refl (Some true)). Qed.
