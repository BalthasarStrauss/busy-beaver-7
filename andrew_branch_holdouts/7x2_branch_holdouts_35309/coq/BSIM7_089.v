(* BSIM7_089.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 89) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13231017632 ops=386614 p=12 *)
Lemma bsim_089_00 : halts (TM_from_str "1RB0LA_0RC1RF_1LC1RD_0RE1LE_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 386630). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=5479742989 ops=390856 p=12 *)
Lemma bsim_089_01 : ~ halts (TM_from_str "1RB1LF_1RC0RB_0RD0RA_1LE0RG_1LC---_0LA1LG_1LB1LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 390872). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=5479742989 ops=390856 p=12 *)
Lemma bsim_089_02 : ~ halts (TM_from_str "1RB1LF_1RC0RB_0RD0RA_1LE1LC_1LC---_0LA1LG_1LB1LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 390872). vm_cast_no_check (eq_refl (Some false)). Qed.
