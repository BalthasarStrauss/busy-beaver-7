(* BSIM7_997.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66523026493134 ops=35256519 p=10 *)
Lemma bsim_997_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_1LE0LD_1RC0LD_0RA1RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35256535). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30325542495122 ops=35311223 p=12 *)
Lemma bsim_997_01 : halts (TM_from_str "1RB1LA_1RC1RG_1LD0RA_---1RE_1LF1LE_1LB0LC_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35311239). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96358252713536 ops=35362697 p=12 *)
Lemma bsim_997_02 : halts (TM_from_str "1RB---_0LC0RC_1RE1LD_1RB0LD_1LF0RE_0LG0LA_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35362713). vm_cast_no_check (eq_refl (Some true)). Qed.
