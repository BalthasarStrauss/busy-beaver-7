(* BSIM7_596.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194727331386 ops=56391061 p=12 *)
Lemma bsim_596_00 : halts (TM_from_str "1RB1LF_0RC1RB_1RD1RF_1LE1LG_0RA0LD_1LA0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56391077). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=167533261793 ops=56397955 p=12 *)
Lemma bsim_596_01 : halts (TM_from_str "1RB1LA_0LC0RC_1RD1LB_1RE1RC_0LA1RF_0RD1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56397971). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=290451506092 ops=56747573 p=12 *)
Lemma bsim_596_02 : halts (TM_from_str "1RB1RG_0LC1RD_1LD1LC_1RE0LF_1RA1RB_0RA1LG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56747589). vm_cast_no_check (eq_refl (Some true)). Qed.
