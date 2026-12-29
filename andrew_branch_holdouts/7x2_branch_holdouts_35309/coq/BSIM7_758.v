(* BSIM7_758.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126945407 ops=1507573 p=12 *)
Lemma bsim_758_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA1RG_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125504015 ops=1507574 p=12 *)
Lemma bsim_758_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB0RG_0RA0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125504040 ops=1507574 p=12 *)
Lemma bsim_758_02 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB0RG_0RA0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.
