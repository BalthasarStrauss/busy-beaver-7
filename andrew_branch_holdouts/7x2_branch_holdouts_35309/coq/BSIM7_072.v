(* BSIM7_072.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 72) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16116796779 ops=354356 p=12 *)
Lemma bsim_072_00 : halts (TM_from_str "1RB1LG_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354372). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20163574423 ops=356098 p=12 *)
Lemma bsim_072_01 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0LC_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 356114). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20163574439 ops=356098 p=12 *)
Lemma bsim_072_02 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0LE_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 356114). vm_cast_no_check (eq_refl (Some true)). Qed.
