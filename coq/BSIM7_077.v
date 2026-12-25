(* BSIM7_077.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 77) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299786524650090 ops=73266637 p=12 *)
Lemma bsim_077_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD0LF_1LE1LF_0LA1LC_0RA---_0LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73266653). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=381156990158 ops=73493190 p=12 *)
Lemma bsim_077_01 : halts (TM_from_str "1RB1RE_1LC0LD_1RD0LB_1LF0RE_1RA1LD_0LG0LB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73493206). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=112987001994998 ops=73684089 p=12 *)
Lemma bsim_077_02 : halts (TM_from_str "1RB0RD_0RC1RF_1RD0LE_1RE1RF_1LC0LE_0RA0RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73684105). vm_cast_no_check (eq_refl (Some true)). Qed.
