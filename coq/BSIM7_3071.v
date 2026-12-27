(* BSIM7_3071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109751246730118 ops=36731237 p=12 *)
Lemma bsim_3071_00 : halts (TM_from_str "1RB1LE_1RC0RB_0LD1RB_0LA1LD_0LG0LF_0RB0LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36731253). vm_cast_no_check (eq_refl (Some true)). Qed.
