(* BSIM7_692.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316549 ops=1507563 p=12 *)
Lemma bsim_692_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC1LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904277503 ops=1507563 p=12 *)
Lemma bsim_692_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RG1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316547 ops=1507563 p=12 *)
Lemma bsim_692_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RG1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
