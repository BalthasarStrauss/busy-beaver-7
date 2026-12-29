(* BSIM7_689.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902836071 ops=1507563 p=12 *)
Lemma bsim_689_00 : halts (TM_from_str "1RB0RC_1LA0LD_---1LB_1LG1LE_1RF1LB_0RD0RF_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316555 ops=1507563 p=12 *)
Lemma bsim_689_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC0LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316551 ops=1507563 p=12 *)
Lemma bsim_689_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
