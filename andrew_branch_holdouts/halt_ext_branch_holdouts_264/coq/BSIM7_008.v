(* BSIM7_008.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15306873916 ops=457581 p=12 *)
Lemma bsim_008_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LD0LB_0RA0LB_0RD1RG_1LA---_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 457597). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15484370993 ops=477854 p=12 *)
Lemma bsim_008_01 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_0LE0LF_1LB0RF_1LG0RE_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15484370993 ops=477854 p=12 *)
Lemma bsim_008_02 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_0LE0LF_1LB0RF_1LG0RE_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.
