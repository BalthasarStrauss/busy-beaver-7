(* BSIM7_18202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81521328148 ops=21952231 p=12 *)
Lemma bsim_18202_00 : halts (TM_from_str "1RB0RD_0LC0RD_1LA0LB_1RE1LF_1RC0RE_1LG---_0LC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21952247). vm_cast_no_check (eq_refl (Some true)). Qed.
