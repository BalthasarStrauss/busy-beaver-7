(* BSIM7_9749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147448069657277 ops=42789795 p=12 *)
Lemma bsim_9749_00 : halts (TM_from_str "1RB0RE_1RC1LF_1LD0LA_---1LA_1RG0LB_0LC0LE_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42789811). vm_cast_no_check (eq_refl (Some true)). Qed.
