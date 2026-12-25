(* BSIM7_449.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39404948686 ops=23996355 p=12 *)
Lemma bsim_449_00 : halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_---0RE_0LF1RB_1RC1LG_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11950011154993 ops=24988196 p=9 *)
Lemma bsim_449_01 : halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LB1LD_0RA0LG_1RE1RF_---0RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24988212). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669593 ops=25172760 p=12 *)
Lemma bsim_449_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LF0LE_1LB0LF_1RB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
