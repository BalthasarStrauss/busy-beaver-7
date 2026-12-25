(* BSIM7_549.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139103587865 ops=31468495 p=12 *)
Lemma bsim_549_00 : halts (TM_from_str "1RB1RC_0RC1RF_1LD0LD_1RA1LE_1LA0LA_---0RG_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31468511). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63088174680 ops=32304721 p=12 *)
Lemma bsim_549_01 : halts (TM_from_str "1RB1RG_0LC0LF_---1LD_1LE0LE_1RB1LB_1RA1RF_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32304737). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64825207654 ops=32765396 p=12 *)
Lemma bsim_549_02 : halts (TM_from_str "1RB0LC_0LC0RD_1LA1LB_1RE0RC_1LF1RB_0LG1LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32765412). vm_cast_no_check (eq_refl (Some true)). Qed.
