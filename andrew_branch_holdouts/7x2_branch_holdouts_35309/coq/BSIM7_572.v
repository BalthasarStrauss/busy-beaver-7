(* BSIM7_572.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 572) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211759736889 ops=1203125 p=12 *)
Lemma bsim_572_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1RF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1203141). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211759736996 ops=1203126 p=12 *)
Lemma bsim_572_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1203142). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211759736921 ops=1203127 p=12 *)
Lemma bsim_572_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1203143). vm_cast_no_check (eq_refl (Some true)). Qed.
