(* BSIM7_831.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54571946082799 ops=41514159 p=8 *)
Lemma bsim_831_00 : halts (TM_from_str "1RB1LF_0LC0RE_1RG0RD_1LA1RC_1RD0LA_0LA1LF_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514175). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=281475077375151 ops=42500118 p=12 *)
Lemma bsim_831_01 : halts (TM_from_str "1RB0LD_1RC0LG_1RD1RA_0RE1RA_1LF0RB_0LB1LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42500134). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=188251949854444 ops=42683849 p=12 *)
Lemma bsim_831_02 : halts (TM_from_str "1RB0LG_0RC0RG_1RD0LC_1RE---_0LF1RG_0LC1LF_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42683865). vm_cast_no_check (eq_refl (Some true)). Qed.
