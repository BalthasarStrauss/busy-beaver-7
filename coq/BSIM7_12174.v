(* BSIM7_12174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18912323423263 ops=32346933 p=4 *)
Lemma bsim_12174_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1LA_0LE0LB_1RF1LD_1LG0LA_0RC0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32346949). vm_cast_no_check (eq_refl (Some true)). Qed.
