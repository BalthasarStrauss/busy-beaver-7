(* BSIM7_748.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19079672210895 ops=32650186 p=12 *)
Lemma bsim_748_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LE1LD_1LC0LD_1RF1LD_1LB1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32650202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87404897929 ops=32758005 p=12 *)
Lemma bsim_748_01 : halts (TM_from_str "1RB1LF_1LC1RE_1RA1LD_0LC0LA_0RG1RA_0LD1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32758021). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24455086161 ops=32789138 p=3 *)
Lemma bsim_748_02 : halts (TM_from_str "1RB1RD_1LC0RF_0RA1LB_1RC0RE_---1RF_1RA0LG_0LB1RD") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 32789154). vm_cast_no_check (eq_refl (Some true)). Qed.
