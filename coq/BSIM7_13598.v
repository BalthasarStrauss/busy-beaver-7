(* BSIM7_13598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24429095540903 ops=21593497 p=10 *)
Lemma bsim_13598_00 : halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RD_1LA1LF_0LA0RG_1LF0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21593513). vm_cast_no_check (eq_refl (Some true)). Qed.
