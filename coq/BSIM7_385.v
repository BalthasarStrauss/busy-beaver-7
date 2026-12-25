(* BSIM7_385.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=361470195964 ops=63003714 p=12 *)
Lemma bsim_385_00 : halts (TM_from_str "1RB1LE_0LC1LC_1LA1RD_1RC0RA_0LG0LF_0RA1LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63003730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158160169685 ops=65001359 p=12 *)
Lemma bsim_385_01 : halts (TM_from_str "1RB1LF_1RC0RD_0LD1RG_0RE1LD_---1LF_1RG0LA_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65001375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=168763399036 ops=74030094 p=12 *)
Lemma bsim_385_02 : halts (TM_from_str "1RB1RE_1LC0RD_1LA1LC_1RG1LE_1RA0LF_0RA1LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74030110). vm_cast_no_check (eq_refl (Some true)). Qed.
