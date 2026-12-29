(* BSIM7_021.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 21) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13235347720 ops=300567 p=12 *)
Lemma bsim_021_00 : halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=13235347694 ops=300567 p=12 *)
Lemma bsim_021_01 : ~ halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=13235347720 ops=300567 p=12 *)
Lemma bsim_021_02 : halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
