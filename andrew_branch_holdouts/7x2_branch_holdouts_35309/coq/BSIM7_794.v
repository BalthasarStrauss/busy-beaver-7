(* BSIM7_794.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92341285232 ops=1528887 p=12 *)
Lemma bsim_794_00 : halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92341285232 ops=1528887 p=12 *)
Lemma bsim_794_01 : halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_0LE0LD_1RB1LD_0RA1RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886775 ops=1528891 p=12 *)
Lemma bsim_794_02 : halts (TM_from_str "1RB1RE_0LC0RC_1RE1LD_1LB1LF_0RA0RE_0LD0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528907). vm_cast_no_check (eq_refl (Some true)). Qed.
