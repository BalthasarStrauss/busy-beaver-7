(* BSIM7_236.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108365007810 ops=816781 p=12 *)
Lemma bsim_236_00 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0LC1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 816797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108364917682 ops=816781 p=12 *)
Lemma bsim_236_01 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 816797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108364917684 ops=816781 p=12 *)
Lemma bsim_236_02 : halts (TM_from_str "1RB0LA_0RC1RE_0RD1RC_1LD1LA_1RF1RB_0RD1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 816797). vm_cast_no_check (eq_refl (Some true)). Qed.
