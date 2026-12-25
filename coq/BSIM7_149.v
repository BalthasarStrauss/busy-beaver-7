(* BSIM7_149.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69509567794 ops=42292338 p=12 *)
Lemma bsim_149_00 : halts (TM_from_str "1RB---_1RC0LF_1RD0RG_1RE0LE_1LB1LD_0RA1LE_0RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42292354). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158145169588778 ops=53847744 p=12 *)
Lemma bsim_149_01 : halts (TM_from_str "1RB0LD_0RC0RE_1LD1RA_1RB1LC_1RF0LB_1LD0RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53847760). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=422212527383053 ops=54796557 p=12 *)
Lemma bsim_149_02 : halts (TM_from_str "1RB1LG_1LC0RC_0LD1RB_1RE1LF_0RB---_1LA0LD_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54796573). vm_cast_no_check (eq_refl (Some true)). Qed.
