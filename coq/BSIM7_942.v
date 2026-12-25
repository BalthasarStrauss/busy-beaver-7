(* BSIM7_942.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113208536970021 ops=30957744 p=12 *)
Lemma bsim_942_00 : halts (TM_from_str "1RB1LC_1LA1RC_1RD---_0RA1RE_0RD1RF_1LG0LF_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30957760). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21518512671960 ops=31256993 p=12 *)
Lemma bsim_942_01 : halts (TM_from_str "1RB1RG_1RC1RF_1LD---_1LA1LE_1RG0LD_0RG1RC_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31257009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=122472505696 ops=31407609 p=8 *)
Lemma bsim_942_02 : halts (TM_from_str "1RB0LG_1LC1RE_1LF0RD_1LA1LD_1LA0RC_0LD---_0LC1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31407625). vm_cast_no_check (eq_refl (Some true)). Qed.
