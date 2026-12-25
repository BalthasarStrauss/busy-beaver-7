(* BSIM7_187.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95094881644365 ops=88755891 p=12 *)
Lemma bsim_187_00 : halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE1RG_0LF0RF_1LA0LG_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88755907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=145862134107524 ops=89991305 p=7 *)
Lemma bsim_187_01 : halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RC1LE_0RF1RE_1RC0RG_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 89991321). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=295375441427 ops=92950095 p=12 *)
Lemma bsim_187_02 : ~ halts (TM_from_str "1RB1LA_0RC0LG_0RD1LF_0RE1RD_1LE1LB_1RB---_1LF0LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 92950111). vm_cast_no_check (eq_refl (Some false)). Qed.
