(* BSIM7_690.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316551 ops=1507563 p=12 *)
Lemma bsim_690_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC1LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316533 ops=1507563 p=12 *)
Lemma bsim_690_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316547 ops=1507563 p=12 *)
Lemma bsim_690_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
