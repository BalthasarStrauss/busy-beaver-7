(* BSIM7_3909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66532559938 ops=21491516 p=8 *)
Lemma bsim_3909_00 : halts (TM_from_str "1RB0LD_0RC0RE_1LC0LA_1LA1RD_0RF0RA_0RG0RC_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21491532). vm_cast_no_check (eq_refl (Some true)). Qed.
