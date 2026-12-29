(* BSIM7_826.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92341445399 ops=1547596 p=12 *)
Lemma bsim_826_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_---0RA_0LF0LG_1LA0RG_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342086009 ops=1547596 p=12 *)
Lemma bsim_826_01 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_---0RA_0LF0LG_1LA1RC_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123120539181 ops=1547596 p=12 *)
Lemma bsim_826_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE0LG_1LA0RC_0LE0LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
