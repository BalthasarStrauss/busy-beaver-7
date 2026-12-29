(* BSIM7_11646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320653144128854 ops=46234710 p=12 *)
Lemma bsim_11646_00 : halts (TM_from_str "1RB0LA_1RC1LD_0RD1RE_0LE0RB_1LA0RF_1RG---_0RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46234726). vm_cast_no_check (eq_refl (Some true)). Qed.
