(* BSIM7_223.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19464084678066 ops=26764807 p=12 *)
Lemma bsim_223_00 : halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1RE1RD_1LF0RD_0LA1LA_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26764823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1170448066339 ops=34802810 p=6 *)
Lemma bsim_223_01 : halts (TM_from_str "1RB---_1LC1LG_1RF1LD_1RE0LB_1LG0RF_0RD0LC_1LB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34802826). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=450901779474953 ops=38255919 p=12 *)
Lemma bsim_223_02 : halts (TM_from_str "1RB1RD_1RC1RF_0RD1RA_0RE0RD_0LF1LB_1LG---_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38255935). vm_cast_no_check (eq_refl (Some true)). Qed.
