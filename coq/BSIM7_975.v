(* BSIM7_975.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52137595056 ops=29499384 p=6 *)
Lemma bsim_975_00 : halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_1LA1LF_1RA0LF_1LG---_1LA0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29499400). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3269421019353 ops=29683758 p=8 *)
Lemma bsim_975_01 : halts (TM_from_str "1RB1RD_1RC0RB_1LA0RC_1LC1RE_0RD1LF_---0LG_0LE1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29683774). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72975105675591 ops=29708922 p=12 *)
Lemma bsim_975_02 : halts (TM_from_str "1RB---_0RC1RB_0RD1RC_0RE0LG_0LF1RA_1LF0LG_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29708938). vm_cast_no_check (eq_refl (Some true)). Qed.
