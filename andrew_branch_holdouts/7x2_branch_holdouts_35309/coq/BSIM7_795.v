(* BSIM7_795.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92342886775 ops=1528891 p=12 *)
Lemma bsim_795_00 : halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1LB1LF_0RA0RE_0LD1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342246167 ops=1528891 p=12 *)
Lemma bsim_795_01 : halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LB1LF_0RA0RE_0LD0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342246167 ops=1528891 p=12 *)
Lemma bsim_795_02 : halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LB1LF_0RA0RE_0LD1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528907). vm_cast_no_check (eq_refl (Some true)). Qed.
