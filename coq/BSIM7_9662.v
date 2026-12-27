(* BSIM7_9662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148409599173744 ops=30693367 p=8 *)
Lemma bsim_9662_00 : halts (TM_from_str "1RB0LA_0RC1RG_1LD0LC_1LE1RF_---0LA_1RB0RF_1RA1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30693383). vm_cast_no_check (eq_refl (Some true)). Qed.
