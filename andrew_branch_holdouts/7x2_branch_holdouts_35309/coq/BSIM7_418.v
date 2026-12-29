(* BSIM7_418.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27166103871 ops=779601 p=12 *)
Lemma bsim_418_00 : halts (TM_from_str "1RB0LC_1RC0RB_0LD1RB_1LF0RE_1LC---_0LA0LG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 779617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20375505772 ops=779601 p=12 *)
Lemma bsim_418_01 : halts (TM_from_str "1RB0RE_1RC0RB_0LD1RB_1LF0RE_1LC---_0LA0LG_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 779617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20375505827 ops=779601 p=12 *)
Lemma bsim_418_02 : halts (TM_from_str "1RB0RE_1RC0RB_0LD1RB_1LF0RE_1LC---_0LA0LG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 779617). vm_cast_no_check (eq_refl (Some true)). Qed.
