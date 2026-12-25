(* BSIM7_379.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121703335559 ops=51489603 p=12 *)
Lemma bsim_379_00 : halts (TM_from_str "1RB1LF_1LC1RA_1LD1LC_1RD1RE_0RG1RB_0LD0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51489619). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72260287262 ops=51796309 p=12 *)
Lemma bsim_379_01 : halts (TM_from_str "1RB1RD_0LC1RA_1LE1RD_0RC1LE_0LF0LC_0RA0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51796325). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=246781613731 ops=51827859 p=12 *)
Lemma bsim_379_02 : halts (TM_from_str "1RB0RB_1LC1RB_1LE1LD_1LB0LA_1RB1RF_1LG0RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51827875). vm_cast_no_check (eq_refl (Some true)). Qed.
