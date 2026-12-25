(* BSIM7_330.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313041135518 ops=86874136 p=12 *)
Lemma bsim_330_00 : halts (TM_from_str "1RB1LC_1RC1LG_1LD0LD_---0RE_0LA1LF_1LE1RG_1LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86874152). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1525847352976915 ops=90756063 p=12 *)
Lemma bsim_330_01 : halts (TM_from_str "1RB1LE_0RC0RA_1RD0RG_1RE---_0LF0LE_1LA1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90756079). vm_cast_no_check (eq_refl (Some true)). Qed.
