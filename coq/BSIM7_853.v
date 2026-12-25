(* BSIM7_853.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 853) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136991373701631 ops=47302263 p=9 *)
Lemma bsim_853_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LB1LE_0RG1RB_1LF0LA_1LC1RC_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47302279). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20170656606214 ops=47304930 p=12 *)
Lemma bsim_853_01 : halts (TM_from_str "1RB0RG_1LC0RF_0RD0LC_1LB1LE_1RB---_0RE1RA_0LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47304946). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=321768816959 ops=47338906 p=9 *)
Lemma bsim_853_02 : halts (TM_from_str "1RB0LG_1RC1RE_1RD0RA_1RE0RF_1LF1LD_1RA0LE_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47338922). vm_cast_no_check (eq_refl (Some true)). Qed.
