(* BSIM7_964.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197461869243 ops=24652338 p=6 *)
Lemma bsim_964_00 : halts (TM_from_str "1RB0LD_1RC1RD_0LA0RE_1LC1LD_0RC1RF_0RG1RE_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24652354). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39414291867663 ops=24775102 p=12 *)
Lemma bsim_964_01 : halts (TM_from_str "1RB0LE_1LC0LF_1RD0RC_1LA0RC_1LB---_1LG1RE_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775118). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301675596275 ops=25100673 p=12 *)
Lemma bsim_964_02 : halts (TM_from_str "1RB0LF_0LC1LF_1RD0RC_1LE1RG_1RA0LD_1RE0RF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25100689). vm_cast_no_check (eq_refl (Some true)). Qed.
