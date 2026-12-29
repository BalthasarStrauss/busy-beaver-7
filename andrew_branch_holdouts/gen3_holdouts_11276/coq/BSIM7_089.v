(* BSIM7_089.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 89) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10760016538 ops=451641 p=12 *)
Lemma bsim_089_00 : ~ halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=10760016545 ops=451641 p=12 *)
Lemma bsim_089_01 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760016544 ops=451641 p=12 *)
Lemma bsim_089_02 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.
