(* BSIM7_18691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301549491077 ops=24246707 p=12 *)
Lemma bsim_18691_00 : halts (TM_from_str "1RB---_1LC0LB_1LE0RD_1RC0RD_0LF0RB_1LG0LB_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
