(* BSIM7_1499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=516813131031 ops=2763079 p=12 *)
Lemma bsim_1499_00 : halts (TM_from_str "1RB0LB_1RC0RG_0RD0RC_1LE1LB_0LF0LA_1LB0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2763095). vm_cast_no_check (eq_refl (Some true)). Qed.
