(* BSIM7_682.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39026092064 ops=23774853 p=12 *)
Lemma bsim_682_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RD1LB_---1RE_1RD1RF_0LB1RG_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23774869). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57082921235284 ops=23848832 p=10 *)
Lemma bsim_682_01 : halts (TM_from_str "1RB1LC_0RC0RG_1RD0LF_1LE0RA_0LA0LE_1RC1RB_0LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23848848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38275183839965 ops=24103078 p=12 *)
Lemma bsim_682_02 : halts (TM_from_str "1RB0RG_1LC0LC_0LD1LB_0RE1RA_1LF---_1RD1RF_0LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24103094). vm_cast_no_check (eq_refl (Some true)). Qed.
