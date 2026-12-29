(* BSIM7_969.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=349052214303 ops=1891815 p=12 *)
Lemma bsim_969_00 : halts (TM_from_str "1RB0RF_1LC0RD_1LA0LC_0RE1RG_0LG0LB_1RE0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1891831). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=349060775851 ops=1891831 p=12 *)
Lemma bsim_969_01 : halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LB0LD_0RF1RA_0LA0LC_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1891847). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=398926513605 ops=1891831 p=12 *)
Lemma bsim_969_02 : halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LB0LD_0RF1RA_0LA0LC_1RF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1891847). vm_cast_no_check (eq_refl (Some true)). Qed.
