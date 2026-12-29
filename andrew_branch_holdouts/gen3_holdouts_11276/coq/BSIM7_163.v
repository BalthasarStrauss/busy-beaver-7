(* BSIM7_163.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120260790332 ops=651976 p=12 *)
Lemma bsim_163_00 : halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651992). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120260790356 ops=651979 p=12 *)
Lemma bsim_163_01 : halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088232599 ops=744157 p=10 *)
Lemma bsim_163_02 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0RG_0RG---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.
