(* BSIM7_333.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=366823937897283 ops=55841607 p=12 *)
Lemma bsim_333_00 : halts (TM_from_str "1RB0LC_1LA1LE_1LD1LG_1LE0LB_1RF0LA_0RB0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55841623). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50491465130 ops=61272652 p=12 *)
Lemma bsim_333_01 : halts (TM_from_str "1RB1LG_1LC1RD_1LD1RC_0RC1RE_0LF0RE_1LA---_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61272668). vm_cast_no_check (eq_refl (Some true)). Qed.
