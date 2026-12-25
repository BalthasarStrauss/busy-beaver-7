(* BSIM7_176.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154630208808052 ops=65465889 p=12 *)
Lemma bsim_176_00 : halts (TM_from_str "1RB0LB_1RC0LA_0RD---_0RE1RF_1LE1RA_1LE0RG_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65465905). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203957472720 ops=74711753 p=12 *)
Lemma bsim_176_01 : halts (TM_from_str "1RB---_0RC1RG_1LD1RE_1RC1LD_1RC0LF_0RG1LE_1LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74711769). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=515887876432915 ops=78308888 p=12 *)
Lemma bsim_176_02 : halts (TM_from_str "1RB1RG_0RC1RD_1LC1RD_1RE1LD_1RF0LE_0RA0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78308904). vm_cast_no_check (eq_refl (Some true)). Qed.
