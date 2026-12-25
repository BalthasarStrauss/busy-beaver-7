(* BSIM7_734.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31682956028913 ops=26427753 p=12 *)
Lemma bsim_734_00 : halts (TM_from_str "1RB1RA_1RC1LB_0RD0RB_1RE0RA_1LF1RG_0RC1LE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26427769). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48246045213351 ops=26428009 p=10 *)
Lemma bsim_734_01 : halts (TM_from_str "1RB0RF_1RC0RE_0LD0RB_0LA1LD_1LB0RG_0LD---_1LD0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26428025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65540488595794 ops=26689352 p=10 *)
Lemma bsim_734_02 : halts (TM_from_str "1RB0LB_1LC1RF_1LF0LD_1RE1LE_0LF0LG_1LA0RF_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26689368). vm_cast_no_check (eq_refl (Some true)). Qed.
