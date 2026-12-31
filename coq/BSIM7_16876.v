(* BSIM7_16876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101986779635468 ops=23228703 p=8 *)
Lemma bsim_16876_00 : halts (TM_from_str "1RB---_1RC1LG_0RD1RF_1LE0RE_0LF0RA_1RB0LB_0RC0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23228719). vm_cast_no_check (eq_refl (Some true)). Qed.
