(* BSIM7_597.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102786912982 ops=1377414 p=12 *)
Lemma bsim_597_00 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_0RG---_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1377430). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102786912984 ops=1377414 p=12 *)
Lemma bsim_597_01 : halts (TM_from_str "1RB0LD_1LC1RE_0LD0LC_1RE1RB_0RA0RF_0RG---_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1377430). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74863154918 ops=1381390 p=12 *)
Lemma bsim_597_02 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LC0LB_1LF0LC_0LG0RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1381406). vm_cast_no_check (eq_refl (Some true)). Qed.
