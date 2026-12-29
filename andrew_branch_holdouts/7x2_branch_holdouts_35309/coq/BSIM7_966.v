(* BSIM7_966.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70033243646 ops=1869984 p=8 *)
Lemma bsim_966_00 : halts (TM_from_str "1RB1LE_0RC0LB_1LD0RF_0LA0LF_1LA---_0LG1RC_0RA0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1870000). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28180150993 ops=1890813 p=12 *)
Lemma bsim_966_01 : halts (TM_from_str "1RB0RB_1LC1RG_0RD0LB_1LE1RC_1RF---_0LE0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28180150993 ops=1890813 p=12 *)
Lemma bsim_966_02 : halts (TM_from_str "1RB0RB_1LC1RG_0RD0LB_1LE1RC_1RF---_0RE0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890829). vm_cast_no_check (eq_refl (Some true)). Qed.
