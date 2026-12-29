(* BSIM7_114.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12470684039 ops=479866 p=12 *)
Lemma bsim_114_00 : halts (TM_from_str "1RB0LD_0RC1RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=67647015492 ops=488999 p=12 *)
Lemma bsim_114_01 : ~ halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LG0RA_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 489015). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=12387669503 ops=498574 p=12 *)
Lemma bsim_114_02 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0LG_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.
