(* BSIM7_697.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54796396085202 ops=31928352 p=12 *)
Lemma bsim_697_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1RF_0LC1LE_0RF0LG_1LA1LB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31928368). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65661159229 ops=31964562 p=12 *)
Lemma bsim_697_01 : halts (TM_from_str "1RB0RC_0LC1LF_1LD1LB_0RE1LG_---1RA_0RD1RE_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31964578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2474069892044 ops=32223761 p=12 *)
Lemma bsim_697_02 : halts (TM_from_str "1RB---_0RC1RF_1RD0RF_1LE0RA_0LB1LF_0RG0RB_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32223777). vm_cast_no_check (eq_refl (Some true)). Qed.
