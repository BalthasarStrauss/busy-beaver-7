(* BSIM7_447.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528785688 ops=807220 p=12 *)
Lemma bsim_447_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RC_1LB0LD_0LC0LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807236). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75903513432 ops=821006 p=12 *)
Lemma bsim_447_01 : halts (TM_from_str "1RB1LD_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 821022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75903513432 ops=821006 p=12 *)
Lemma bsim_447_02 : halts (TM_from_str "1RB1LD_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC1RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 821022). vm_cast_no_check (eq_refl (Some true)). Qed.
