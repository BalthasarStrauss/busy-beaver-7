(* BSIM7_695.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902836061 ops=1507563 p=12 *)
Lemma bsim_695_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA1LG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902836071 ops=1507563 p=12 *)
Lemma bsim_695_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902836073 ops=1507563 p=12 *)
Lemma bsim_695_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA1LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
