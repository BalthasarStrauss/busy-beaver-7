(* BSIM7_830.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123120539175 ops=1547596 p=12 *)
Lemma bsim_830_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE1LG_1LA0RC_0LE0LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123120539175 ops=1547596 p=12 *)
Lemma bsim_830_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE1LG_1LA0RC_0LE0LC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123120539177 ops=1547596 p=12 *)
Lemma bsim_830_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE1LG_1LA0RC_0LE0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
