(* BSIM7_647.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735433713541 ops=26317221 p=12 *)
Lemma bsim_647_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LD0RD_1LA1RE_0LF1LF_1LB0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26317237). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152467658581628 ops=26404927 p=10 *)
Lemma bsim_647_01 : halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_0RB1LB_1RF0RC_1RA1RG_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26404943). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54188938075 ops=26450485 p=12 *)
Lemma bsim_647_02 : halts (TM_from_str "1RB1RF_0LC0RF_1RD1LC_0RA1LE_0LA0LD_1RG---_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.
