(* BSIM7_839.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144731076590482 ops=44563286 p=10 *)
Lemma bsim_839_00 : halts (TM_from_str "1RB0LB_1RC1LD_1LA---_1LE1RF_1LC1RA_0LA0RG_0RF1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44563302). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153971910019 ops=44574449 p=12 *)
Lemma bsim_839_01 : halts (TM_from_str "1RB1LF_1RC1LD_1RD1RG_1LB1RE_---0RA_0LA1LD_0RE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44574465). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=133984104324 ops=44674859 p=12 *)
Lemma bsim_839_02 : halts (TM_from_str "1RB1LB_1LC1RD_1LA0RA_1RG0RE_1RA1LF_0LE1RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44674875). vm_cast_no_check (eq_refl (Some true)). Qed.
