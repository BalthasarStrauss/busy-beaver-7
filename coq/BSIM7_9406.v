(* BSIM7_9406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=319137829160645 ops=42240474 p=12 *)
Lemma bsim_9406_00 : halts (TM_from_str "1RB---_1LC0RF_0LD0LB_1RE1LA_0RF1RG_1LB0RD_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42240490). vm_cast_no_check (eq_refl (Some true)). Qed.
