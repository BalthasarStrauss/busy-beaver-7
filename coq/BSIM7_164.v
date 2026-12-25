(* BSIM7_164.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75109648374191 ops=40860096 p=10 *)
Lemma bsim_164_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE1LD_0LA0RD_1LG---_1LD0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40860112). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79855346877 ops=45625502 p=12 *)
Lemma bsim_164_01 : halts (TM_from_str "1RB0LE_1LC1RA_1RA0RD_---1LB_1RF1LA_1RG1RD_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45625518). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=201690868194 ops=59573457 p=12 *)
Lemma bsim_164_02 : halts (TM_from_str "1RB0LA_1LC0RA_---0LD_1LE1LG_1RF1RC_1LC1RE_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59573473). vm_cast_no_check (eq_refl (Some true)). Qed.
