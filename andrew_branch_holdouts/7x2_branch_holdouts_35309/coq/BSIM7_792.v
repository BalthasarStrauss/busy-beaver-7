(* BSIM7_792.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92341925840 ops=1528887 p=12 *)
Lemma bsim_792_00 : halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92341925840 ops=1528887 p=12 *)
Lemma bsim_792_01 : halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA0LD_1RB1RF_0RE1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92341285232 ops=1528887 p=12 *)
Lemma bsim_792_02 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1RB1RF_0RE0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1528903). vm_cast_no_check (eq_refl (Some true)). Qed.
