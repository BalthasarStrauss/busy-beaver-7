(* BSIM7_397.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33781841630 ops=725389 p=12 *)
Lemma bsim_397_00 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1RE0RG_0LB1LE_1RE0LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269405114 ops=725389 p=12 *)
Lemma bsim_397_01 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1RE1RG_0LB1LE_1LE0LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025698406 ops=725389 p=12 *)
Lemma bsim_397_02 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1RE1RG_0LB1LE_1RE0LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.
