(* BSIM7_737.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902836112 ops=1507566 p=12 *)
Lemma bsim_737_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA0LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902836091 ops=1507566 p=12 *)
Lemma bsim_737_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1LA0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903797047 ops=1507566 p=12 *)
Lemma bsim_737_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_1LF1LC_0RD0RE_1RG0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.
