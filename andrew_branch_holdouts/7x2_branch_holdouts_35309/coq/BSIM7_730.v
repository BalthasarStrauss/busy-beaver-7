(* BSIM7_730.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343367275 ops=1507565 p=12 *)
Lemma bsim_730_00 : halts (TM_from_str "1RB1LD_0LC0RG_---1RD_0LE0LF_1LA0RF_1LD0LB_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886803 ops=1507565 p=12 *)
Lemma bsim_730_01 : halts (TM_from_str "1RB1LD_1LC0RF_---0RA_0LE0LG_1LA0RG_1RB0RF_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343527413 ops=1507565 p=12 *)
Lemma bsim_730_02 : halts (TM_from_str "1RB1LD_1LC0RF_---0RA_0LE0LG_1LA1RB_1RB0RF_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.
