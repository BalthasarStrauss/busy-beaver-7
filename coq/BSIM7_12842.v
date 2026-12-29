(* BSIM7_12842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110309839050727 ops=29318003 p=10 *)
Lemma bsim_12842_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_0LB0LG_1LF0LA_1RA---_0LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29318019). vm_cast_no_check (eq_refl (Some true)). Qed.
