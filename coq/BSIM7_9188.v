(* BSIM7_9188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4589404367035 ops=36256280 p=10 *)
Lemma bsim_9188_00 : halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0LE1LB_1RA0LF_1RB0RG_1RF1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36256296). vm_cast_no_check (eq_refl (Some true)). Qed.
