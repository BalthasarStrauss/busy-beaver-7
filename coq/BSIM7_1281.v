(* BSIM7_1281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26803411948474 ops=20547193 p=10 *)
Lemma bsim_1281_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD1RB_---1LE_0LF1LF_0LA0LB_0LC0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20547209). vm_cast_no_check (eq_refl (Some true)). Qed.
