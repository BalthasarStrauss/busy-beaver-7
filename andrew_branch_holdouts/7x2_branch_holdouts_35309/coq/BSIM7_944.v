(* BSIM7_944.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92345609448 ops=1632992 p=12 *)
Lemma bsim_944_00 : halts (TM_from_str "1RB1LG_0RC---_0LD1RF_1LE1LA_0LA1LE_0RC0RF_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984464 ops=1632992 p=12 *)
Lemma bsim_944_01 : halts (TM_from_str "1RB1LG_0RC---_0LD1RF_1LE1LA_0LA1LE_0RC0RF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123127586007 ops=1632992 p=12 *)
Lemma bsim_944_02 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE1LF_0LA0RF_---1LD_0RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.
