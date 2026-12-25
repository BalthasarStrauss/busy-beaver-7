(* BSIM7_341.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=912599832923189 ops=59246268 p=10 *)
Lemma bsim_341_00 : halts (TM_from_str "1RB1RE_1LC0LD_1LA1LC_0LF0RE_1RA0LB_0RB0LG_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 59246284). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36041367084 ops=95120611 p=11 *)
Lemma bsim_341_01 : halts (TM_from_str "1RB0LG_0RC0RB_1LD0RG_1LE---_0LF1LE_1LG1LC_1LA0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 95120627). vm_cast_no_check (eq_refl (Some true)). Qed.
