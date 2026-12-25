(* BSIM7_126.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92813005013067 ops=21908164 p=11 *)
Lemma bsim_126_00 : halts (TM_from_str "1RB0RD_1RC0LF_1LD1RG_---1LE_1LF0RA_0RB0LE_0RE1RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 21908180). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76898981334095 ops=36840740 p=12 *)
Lemma bsim_126_01 : halts (TM_from_str "1RB0RA_0LC0RC_1RA1LD_0LE0LF_1LB1RF_1LC0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36840756). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4965058748800 ops=43645496 p=12 *)
Lemma bsim_126_02 : halts (TM_from_str "1RB---_0RC1LG_1RD0LE_0RE0RC_1LF0RA_1LC0LF_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43645512). vm_cast_no_check (eq_refl (Some true)). Qed.
