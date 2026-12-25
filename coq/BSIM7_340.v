(* BSIM7_340.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44370686912466 ops=44363942 p=12 *)
Lemma bsim_340_00 : halts (TM_from_str "1RB1LD_1RC1LB_1LA0RF_1LA0LE_1LA---_1RG0RB_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44363958). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=259242546119 ops=44939362 p=12 *)
Lemma bsim_340_01 : halts (TM_from_str "1RB0LC_1LA0LG_1RD1LC_0RE0LA_0RE0RF_1LF1LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44939378). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=118608973393256 ops=53847744 p=12 *)
Lemma bsim_340_02 : halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---0RE_1LA1RA_1RC0LB_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53847760). vm_cast_no_check (eq_refl (Some true)). Qed.
