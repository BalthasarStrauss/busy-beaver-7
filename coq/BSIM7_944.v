(* BSIM7_944.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70399959070519 ops=32095861 p=12 *)
Lemma bsim_944_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RA_0RE0LA_1LA1RG_0LB0LF_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32095877). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8500649442092 ops=32329209 p=12 *)
Lemma bsim_944_02 : halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LB0RA_1LF1RE_0RE1LG_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32329225). vm_cast_no_check (eq_refl (Some true)). Qed.
