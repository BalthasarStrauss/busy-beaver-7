(* BSIM7_951.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19886274537 ops=1673333 p=6 *)
Lemma bsim_951_00 : halts (TM_from_str "1RB---_1LC1RF_1LD0LB_1LE1LB_1RB0LA_1LF0RG_0RD1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1673349). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19886274537 ops=1673333 p=6 *)
Lemma bsim_951_01 : halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD1RB_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1673349). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19886285885 ops=1673333 p=6 *)
Lemma bsim_951_02 : halts (TM_from_str "1RB0LG_1LC1RE_1LD0LB_1LA1LB_1LE0RF_0RD1RB_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1673349). vm_cast_no_check (eq_refl (Some true)). Qed.
