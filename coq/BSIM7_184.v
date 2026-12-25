(* BSIM7_184.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=266880087281117 ops=72949001 p=12 *)
Lemma bsim_184_00 : halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1LE1LG_0RA0LF_1RA0RF_1LF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72949017). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=756472848847979 ops=73054205 p=12 *)
Lemma bsim_184_01 : halts (TM_from_str "1RB0RB_0RC1LD_0RD0LE_1LE1RF_1LA0LE_---0RG_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73054221). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=6467946645391 ops=73114573 p=12 *)
Lemma bsim_184_02 : halts (TM_from_str "1RB0LC_0RC0RA_1LD0RA_0LE0LF_0RG1RC_1LA0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73114589). vm_cast_no_check (eq_refl (Some true)). Qed.
