(* BSIM7_9743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61555080943618 ops=42768951 p=12 *)
Lemma bsim_9743_00 : halts (TM_from_str "1RB1LE_0LC0RA_1LA0RD_0RE---_0LF1RC_0LG0LB_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42768967). vm_cast_no_check (eq_refl (Some true)). Qed.
