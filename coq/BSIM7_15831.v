(* BSIM7_15831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40722035146058 ops=27542348 p=12 *)
Lemma bsim_15831_00 : halts (TM_from_str "1RB0LF_1LC1RE_0LD1LC_1RE0LA_0RB0RE_0LG---_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27542364). vm_cast_no_check (eq_refl (Some true)). Qed.
