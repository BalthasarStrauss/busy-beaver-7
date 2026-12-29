(* BSIM7_023.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 23) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11470872997 ops=285790 p=12 *)
Lemma bsim_023_00 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA0RF_0LA1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 285806). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10037071888 ops=285790 p=12 *)
Lemma bsim_023_01 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA1RF_1RC0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 285806). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235289493 ops=300567 p=12 *)
Lemma bsim_023_02 : halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LB1RE_0LF1RF_1RG0RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
