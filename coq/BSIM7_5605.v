(* BSIM7_5605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142677811553090 ops=30206933 p=10 *)
Lemma bsim_5605_00 : halts (TM_from_str "1RB0LB_1RC---_1LD1LC_0LE0LA_1LF0RF_1RE1RG_0LC0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30206949). vm_cast_no_check (eq_refl (Some true)). Qed.
