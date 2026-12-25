(* BSIM7_266.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553174987971 ops=22086648 p=12 *)
Lemma bsim_266_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD1RF_0LF0LE_0LA1LC_1RA1LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086664). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63331016223982 ops=22229209 p=12 *)
Lemma bsim_266_01 : halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0RG_0LB1LA_1LG0RF_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22229225). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=6091349496398 ops=25968748 p=12 *)
Lemma bsim_266_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0RD_1LF0LE_1LB1LG_1RB1LD_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25968764). vm_cast_no_check (eq_refl (Some true)). Qed.
