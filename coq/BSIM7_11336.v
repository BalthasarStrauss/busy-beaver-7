(* BSIM7_11336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965067925582 ops=46907484 p=8 *)
Lemma bsim_11336_00 : halts (TM_from_str "1RB---_0LB0LC_1RD0RF_1LE0RF_0LF0LD_1RG0LA_1RD0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46907500). vm_cast_no_check (eq_refl (Some true)). Qed.
