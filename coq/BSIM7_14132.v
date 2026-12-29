(* BSIM7_14132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50284828617685 ops=20383526 p=12 *)
Lemma bsim_14132_00 : halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1LE0LA_0LF1LE_1LB0RG_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383542). vm_cast_no_check (eq_refl (Some true)). Qed.
