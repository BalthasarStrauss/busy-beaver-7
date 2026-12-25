(* BSIM7_741.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=38505590680 ops=30417337 p=8 *)
Lemma bsim_741_00 : ~ halts (TM_from_str "1RB1LD_0RC0RE_1RD0RA_1LA0LG_1RB1LF_0LE0LB_---1RF") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 30417353). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=44101575709461 ops=30679357 p=12 *)
Lemma bsim_741_01 : halts (TM_from_str "1RB0LE_1RC0RA_0RD0RG_1LE---_0RF0LF_1LA1LF_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30679373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51077140274020 ops=30717072 p=12 *)
Lemma bsim_741_02 : halts (TM_from_str "1RB0RG_1LC0RF_0LE0LD_0LC0LA_1LA0RB_1RE0RF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30717088). vm_cast_no_check (eq_refl (Some true)). Qed.
