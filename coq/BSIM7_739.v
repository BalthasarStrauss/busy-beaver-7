(* BSIM7_739.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 739) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145588119253 ops=29194090 p=12 *)
Lemma bsim_739_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LF1RD_1RG0LE_0LC1LB_1LA1LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773896639334 ops=29471573 p=12 *)
Lemma bsim_739_01 : halts (TM_from_str "1RB1LD_0LC0LD_1LE0RD_1LB---_1RF0LA_0LC0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86922271200774 ops=29682957 p=12 *)
Lemma bsim_739_02 : halts (TM_from_str "1RB0LA_1RC1RE_1RD0RG_1LE0RE_1RF1LA_1LC0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29682973). vm_cast_no_check (eq_refl (Some true)). Qed.
