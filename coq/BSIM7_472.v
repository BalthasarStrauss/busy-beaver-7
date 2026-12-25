(* BSIM7_472.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31864603195635 ops=22618185 p=12 *)
Lemma bsim_472_00 : halts (TM_from_str "1RB1RA_0RC0RA_0RD0LE_1LE0RG_0LF0LB_1LC0LB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22618201). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301725273817 ops=27083432 p=12 *)
Lemma bsim_472_01 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RE_1LF1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=55683554528 ops=37443153 p=12 *)
Lemma bsim_472_02 : halts (TM_from_str "1RB1LD_1RC0RC_1LA1RA_---0LE_1LC0LF_1LB0LG_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37443169). vm_cast_no_check (eq_refl (Some true)). Qed.
