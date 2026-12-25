(* BSIM7_644.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4745561772103 ops=24852102 p=12 *)
Lemma bsim_644_00 : halts (TM_from_str "1RB---_1RC0RB_1LD0RF_0LE0LD_0RF1LD_1LA1RG_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24852118). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153419281116649 ops=24873742 p=12 *)
Lemma bsim_644_01 : halts (TM_from_str "1RB0RC_1LC1RA_1RD1LC_1LG0LE_1RF1LE_0RF0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24873758). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64369190791936 ops=25463807 p=10 *)
Lemma bsim_644_02 : halts (TM_from_str "1RB0RE_1LC0RD_1LF0LD_1RE1LF_1RC1RG_1RA0LF_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25463823). vm_cast_no_check (eq_refl (Some true)). Qed.
