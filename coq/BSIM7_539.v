(* BSIM7_539.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112747481069 ops=28209237 p=12 *)
Lemma bsim_539_00 : halts (TM_from_str "1RB1RA_1LC1RG_0LD1LC_1LE1LG_1RF0RA_---0RE_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28209253). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=55878737183 ops=28326246 p=12 *)
Lemma bsim_539_01 : halts (TM_from_str "1RB1LF_0RC1LG_1RD0RA_1LE1LD_0RF0LB_0LA1RC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28326262). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98549618560 ops=28367867 p=12 *)
Lemma bsim_539_02 : halts (TM_from_str "1RB1LF_1RC0RA_1LD1RB_0LA0LE_0LA1LE_0LG---_1LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28367883). vm_cast_no_check (eq_refl (Some true)). Qed.
