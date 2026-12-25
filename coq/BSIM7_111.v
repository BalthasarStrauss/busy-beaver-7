(* BSIM7_111.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61086282896045 ops=34186805 p=12 *)
Lemma bsim_111_00 : halts (TM_from_str "1RB0LD_0LC---_1RD1RC_0LE0RC_1LB1RF_1LG0LD_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34186821). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76623991590181 ops=39146401 p=12 *)
Lemma bsim_111_01 : halts (TM_from_str "1RB1RA_1RC1RD_0LD0LC_1RE1LC_1RF1LD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39146417). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=155503527780 ops=40542612 p=12 *)
Lemma bsim_111_02 : halts (TM_from_str "1RB0RG_0LC1RE_0RD0LD_1LA1LD_1RF0RB_0LD0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40542628). vm_cast_no_check (eq_refl (Some true)). Qed.
