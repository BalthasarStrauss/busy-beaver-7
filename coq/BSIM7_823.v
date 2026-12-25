(* BSIM7_823.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57153377675119 ops=37333784 p=12 *)
Lemma bsim_823_00 : halts (TM_from_str "1RB0LA_1LC1RG_0LD1LC_1LE0RA_1LF1RG_1LA---_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37333800). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80418739239879 ops=37427759 p=12 *)
Lemma bsim_823_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LF1LA_0RA0LE_1LG0LC_0LA1LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37427775). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=305177279889825 ops=37449581 p=12 *)
Lemma bsim_823_02 : halts (TM_from_str "1RB1RA_0RC1LD_0LD0RF_1LE1RD_1RF0LE_1RA0RG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37449597). vm_cast_no_check (eq_refl (Some true)). Qed.
