(* BSIM7_534.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139812865736 ops=1084168 p=12 *)
Lemma bsim_534_00 : halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LE1LB_0RG1LF_0LA1RC_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084184). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744250211 ops=1084169 p=12 *)
Lemma bsim_534_01 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_0RF0LF_1LG1RD_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084185). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744932875 ops=1084169 p=12 *)
Lemma bsim_534_02 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RA_0RF0LF_1LG1RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084185). vm_cast_no_check (eq_refl (Some true)). Qed.
