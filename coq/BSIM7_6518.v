(* BSIM7_6518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301557134093 ops=24246707 p=12 *)
Lemma bsim_6518_00 : halts (TM_from_str "1RB---_1LC0LB_1LF0RD_1RC0RE_1RC0LA_0LG0RG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
