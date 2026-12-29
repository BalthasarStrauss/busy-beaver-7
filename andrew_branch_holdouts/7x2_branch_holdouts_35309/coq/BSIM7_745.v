(* BSIM7_745.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126464938 ops=1507568 p=12 *)
Lemma bsim_745_00 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1RE1LG_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507584). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125503987 ops=1507571 p=12 *)
Lemma bsim_745_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB1RG_0RA0RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125503989 ops=1507571 p=12 *)
Lemma bsim_745_02 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB1RG_0RA0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.
