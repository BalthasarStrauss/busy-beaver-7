(* BSIM7_491.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33842224303 ops=883338 p=8 *)
Lemma bsim_491_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD0RG_0LE1LF_1LB1LE_1RE1RB_---0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 883354). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102658640853 ops=884994 p=12 *)
Lemma bsim_491_01 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 885010). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102658640833 ops=884994 p=12 *)
Lemma bsim_491_02 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 885010). vm_cast_no_check (eq_refl (Some true)). Qed.
