(* BSIM7_871.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905238396 ops=1547610 p=12 *)
Lemma bsim_871_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_1RB1RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718874 ops=1547610 p=12 *)
Lemma bsim_871_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RG1RD_1LE1RA_---0LF_0LC0LF_0LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905238396 ops=1547610 p=12 *)
Lemma bsim_871_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RG1RD_1LE1RA_---0LF_0LC0LF_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.
