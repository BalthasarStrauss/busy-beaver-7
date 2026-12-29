(* BSIM7_416.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49388124699 ops=752007 p=12 *)
Lemma bsim_416_00 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 752023). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38243171219 ops=754341 p=12 *)
Lemma bsim_416_01 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0LE_1RB1LE_0LA0RA_1RC1LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 754357). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38244368753 ops=754341 p=12 *)
Lemma bsim_416_02 : halts (TM_from_str "1RB0RA_1LC0LD_1RA1LD_0LE0RE_1RA0LF_1RB1LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 754357). vm_cast_no_check (eq_refl (Some true)). Qed.
