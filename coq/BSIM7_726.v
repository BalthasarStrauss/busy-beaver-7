(* BSIM7_726.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23428981900696 ops=22376603 p=12 *)
Lemma bsim_726_00 : halts (TM_from_str "1RB0LF_0RC0RA_0RD1RE_1RE0RG_1LA0LD_0LE1LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22376619). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104790654006590 ops=22525596 p=12 *)
Lemma bsim_726_01 : halts (TM_from_str "1RB0LG_1LC0RB_1LD1LD_1LE1LD_0LF1LA_0RA1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23651443814744 ops=22854323 p=12 *)
Lemma bsim_726_02 : halts (TM_from_str "1RB1RG_1RC0RE_1LD0RF_0LE1LD_1RA0LD_1RA1RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22854339). vm_cast_no_check (eq_refl (Some true)). Qed.
