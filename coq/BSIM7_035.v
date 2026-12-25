(* BSIM7_035.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 35) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144678319483549 ops=37198208 p=7 *)
Lemma bsim_035_00 : halts (TM_from_str "1RB1RC_1LC0LB_0RD1LB_0RG1LE_1RF0RA_1LC0RE_0LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=192450560982454 ops=37508745 p=12 *)
Lemma bsim_035_01 : halts (TM_from_str "1RB0RG_1RC0RB_1LD1LG_---0LE_1LF1RC_1LB1LC_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37508761). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102464744471908 ops=38055396 p=12 *)
Lemma bsim_035_02 : halts (TM_from_str "1RB0LF_1RC1RG_1RD0RB_0RE1RB_1RF0LG_1LA0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38055412). vm_cast_no_check (eq_refl (Some true)). Qed.
