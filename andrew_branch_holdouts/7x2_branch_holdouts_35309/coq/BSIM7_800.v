(* BSIM7_800.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900593911 ops=1547596 p=12 *)
Lemma bsim_800_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0LD0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900593921 ops=1547596 p=12 *)
Lemma bsim_800_01 : halts (TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0LD0LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900593925 ops=1547596 p=12 *)
Lemma bsim_800_02 : halts (TM_from_str "1RB1LC_1RC0RB_0LD0LE_1LA0RE_1LF0RD_0LD0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
