(* BSIM7_141.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468472141720 ops=22844492 p=12 *)
Lemma bsim_141_00 : halts (TM_from_str "1RB0LC_0LC1RG_1LC0LD_0LE1LF_1RA---_1LA0RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844508). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58724702752368 ops=27399766 p=12 *)
Lemma bsim_141_01 : halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_0LA1LB_1RG0LD_1RA0RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27399782). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83840562680039 ops=28982785 p=12 *)
Lemma bsim_141_02 : halts (TM_from_str "1RB1LC_0RC0RB_1LD0LG_0LE1LD_1LA0LF_0LD0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28982801). vm_cast_no_check (eq_refl (Some true)). Qed.
