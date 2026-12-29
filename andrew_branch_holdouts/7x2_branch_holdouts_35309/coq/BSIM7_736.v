(* BSIM7_736.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316592 ops=1507566 p=12 *)
Lemma bsim_736_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316569 ops=1507566 p=12 *)
Lemma bsim_736_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_0RC0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902836112 ops=1507566 p=12 *)
Lemma bsim_736_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.
