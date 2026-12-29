(* BSIM7_092.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 92) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760016543 ops=451641 p=12 *)
Lemma bsim_092_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760016544 ops=451641 p=12 *)
Lemma bsim_092_01 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448409 ops=463459 p=12 *)
Lemma bsim_092_02 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0LG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.
