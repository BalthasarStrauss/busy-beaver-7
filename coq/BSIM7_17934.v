(* BSIM7_17934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33523237563093 ops=20383526 p=12 *)
Lemma bsim_17934_00 : halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1LE0LA_0LF1LE_1LB0RG_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383542). vm_cast_no_check (eq_refl (Some true)). Qed.
