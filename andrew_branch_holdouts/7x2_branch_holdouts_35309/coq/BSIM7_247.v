(* BSIM7_247.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27856740739 ops=506375 p=12 *)
Lemma bsim_247_00 : halts (TM_from_str "1RB---_1RC0RC_0RD1RB_1RE1LF_1RF0RC_1LD1RG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506391). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27856977023 ops=506375 p=12 *)
Lemma bsim_247_01 : halts (TM_from_str "1RB---_1RC0RC_0RD1RB_1RE1LF_1RF1LC_1LD1RG_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506391). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27856977023 ops=506375 p=12 *)
Lemma bsim_247_02 : halts (TM_from_str "1RB---_1RC0RC_0RD1RB_1RE1LF_1RF1LC_1LD1RG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506391). vm_cast_no_check (eq_refl (Some true)). Qed.
