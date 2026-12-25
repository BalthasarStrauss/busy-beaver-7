(* BSIM7_895.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10306502388818 ops=35429289 p=6 *)
Lemma bsim_895_00 : halts (TM_from_str "1RB0LB_0RC1LA_1LD1RE_0LA1RG_0RF0RD_0LG0RC_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35429305). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78615483247 ops=35615204 p=8 *)
Lemma bsim_895_01 : halts (TM_from_str "1RB0RE_1RC1LB_0RD1LA_0LE---_1LF0LE_1RG1LB_1RA0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35615220). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34625448020923 ops=35666284 p=12 *)
Lemma bsim_895_02 : halts (TM_from_str "1RB1RA_1RC0RB_0LD1RB_0LE1LD_1LF1LG_0LA0LB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666300). vm_cast_no_check (eq_refl (Some true)). Qed.
