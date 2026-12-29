(* BSIM7_009.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15484370993 ops=477854 p=12 *)
Lemma bsim_009_00 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_0LE0LF_1LB0RF_1LG0RE_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15484370993 ops=477854 p=12 *)
Lemma bsim_009_01 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_0LE0LF_1LB0RF_1LG0RE_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15484269405 ops=477854 p=12 *)
Lemma bsim_009_02 : halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1LE1LB_1RF0LA_1RG1LF_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.
