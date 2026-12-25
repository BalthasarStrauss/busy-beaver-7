(* BSIM7_226.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59355292690934 ops=21128346 p=12 *)
Lemma bsim_226_00 : halts (TM_from_str "1RB0RC_1LC1RG_1RA1LD_1RE0LD_0LC0RF_1LC0LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21128362). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=170740166080 ops=31517326 p=12 *)
Lemma bsim_226_01 : halts (TM_from_str "1RB1LF_0RC0RA_1RD1RG_1RE1RA_1LB0LE_0LA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31517342). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=122762773253633 ops=34818607 p=10 *)
Lemma bsim_226_02 : halts (TM_from_str "1RB1LC_1LA0RG_1RD1LD_1LE1RE_1LB1RF_0RE0LA_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34818623). vm_cast_no_check (eq_refl (Some true)). Qed.
