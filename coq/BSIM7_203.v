(* BSIM7_203.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1532676392061 ops=22463279 p=12 *)
Lemma bsim_203_00 : halts (TM_from_str "1RB1LF_1LC0RB_1LD1LC_0LE1LA_0RA0LC_0LE0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22463295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=585632264742 ops=39718533 p=12 *)
Lemma bsim_203_01 : halts (TM_from_str "1RB0RC_0RC1RB_1LD0RA_0LE0LF_1RE1LF_0LG0LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39718549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4965040395332 ops=43645496 p=12 *)
Lemma bsim_203_02 : halts (TM_from_str "1RB---_0RC0LG_1RD0LE_0RE0RC_1LF0RA_1LC0LF_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43645512). vm_cast_no_check (eq_refl (Some true)). Qed.
