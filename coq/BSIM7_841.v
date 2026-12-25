(* BSIM7_841.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65007380353018 ops=44793923 p=12 *)
Lemma bsim_841_00 : halts (TM_from_str "1RB1LG_1RC1RC_1RD1RA_1LE1LF_0RD0LD_0LA1LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44793939). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=146290627717774 ops=44842470 p=12 *)
Lemma bsim_841_01 : halts (TM_from_str "1RB1LG_0RC0RD_1LD1RF_0LE0LD_1RA1LD_1RA---_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44842486). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125585736871545 ops=44871626 p=12 *)
Lemma bsim_841_02 : halts (TM_from_str "1RB1LB_0LC0LF_0RG1RD_0RE---_1LB0LE_1LE0RC_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44871642). vm_cast_no_check (eq_refl (Some true)). Qed.
