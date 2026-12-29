(* BSIM7_088.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 88) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760016545 ops=451641 p=12 *)
Lemma bsim_088_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=10760016538 ops=451641 p=12 *)
Lemma bsim_088_01 : ~ halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=10760016543 ops=451641 p=12 *)
Lemma bsim_088_02 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.
