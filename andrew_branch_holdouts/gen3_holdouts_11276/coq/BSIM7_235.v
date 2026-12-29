(* BSIM7_235.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51527501620 ops=807212 p=12 *)
Lemma bsim_235_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501619 ops=807212 p=12 *)
Lemma bsim_235_01 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LD0LF_0LE1RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108365007808 ops=816781 p=12 *)
Lemma bsim_235_02 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 816797). vm_cast_no_check (eq_refl (Some true)). Qed.
