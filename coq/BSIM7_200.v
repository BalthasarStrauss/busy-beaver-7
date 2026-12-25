(* BSIM7_200.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148742127122934 ops=84970385 p=12 *)
Lemma bsim_200_00 : halts (TM_from_str "1RB---_1LC1LD_1RF0LD_1LA1LE_0LB0RG_1RG0RF_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84970401). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=443737228550 ops=86333355 p=12 *)
Lemma bsim_200_01 : halts (TM_from_str "1RB0LF_1LC1RC_1LB1RD_1RE0LB_1LA0RC_---0LG_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=148180947870 ops=86371039 p=12 *)
Lemma bsim_200_02 : halts (TM_from_str "1RB1RD_0LC1LB_1RE0LD_0RB0RE_1LA0RF_1LG1RF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371055). vm_cast_no_check (eq_refl (Some true)). Qed.
