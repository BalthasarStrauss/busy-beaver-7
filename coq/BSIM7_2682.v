(* BSIM7_2682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29940266013707 ops=22113891 p=10 *)
Lemma bsim_2682_00 : halts (TM_from_str "1RB1LB_0LC---_1LF1LD_1RE1LG_1RC0RD_1LG0LG_0LA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22113907). vm_cast_no_check (eq_refl (Some true)). Qed.
