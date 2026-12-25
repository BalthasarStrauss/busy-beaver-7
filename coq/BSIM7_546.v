(* BSIM7_546.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62447028354 ops=31417829 p=12 *)
Lemma bsim_546_00 : halts (TM_from_str "1RB1RC_1LC0RA_0RA0LD_1LE0LA_1RF1RG_0LB1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62435427492 ops=31417829 p=12 *)
Lemma bsim_546_01 : halts (TM_from_str "1RB1RC_1LC0RA_0RA0LD_1LE0LA_1RF1RG_1LE1RE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83221433490 ops=31417829 p=12 *)
Lemma bsim_546_02 : halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1LE0LA_1RF1RC_1LE1RE_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.
