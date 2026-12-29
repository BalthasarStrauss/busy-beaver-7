(* BSIM7_854.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92341445399 ops=1547596 p=12 *)
Lemma bsim_854_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_---0RE_1LF0LC_0LG0LE_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342086009 ops=1547596 p=12 *)
Lemma bsim_854_01 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0RB_---0RE_1LF0LC_0LG0LE_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92340964929 ops=1547596 p=12 *)
Lemma bsim_854_02 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_---0LE_1LA1RC_0LE0LG_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
