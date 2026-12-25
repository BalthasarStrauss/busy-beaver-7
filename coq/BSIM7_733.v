(* BSIM7_733.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210858423301 ops=26067250 p=6 *)
Lemma bsim_733_00 : halts (TM_from_str "1RB0RA_0LC0RB_1LE0RD_1LB1LG_1LF0RF_0RD1LD_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26067266). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=113851111159143 ops=26077408 p=12 *)
Lemma bsim_733_01 : halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA0LG_1RF1LE_---0RD_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26077424). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3851753872665 ops=26185420 p=12 *)
Lemma bsim_733_02 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_1LC0RE_0LD1RA_0RG1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26185436). vm_cast_no_check (eq_refl (Some true)). Qed.
