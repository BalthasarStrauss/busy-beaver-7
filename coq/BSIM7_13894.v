(* BSIM7_13894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86523210236 ops=22479068 p=12 *)
Lemma bsim_13894_00 : halts (TM_from_str "1RB0RF_1LC0RB_1RE1LD_0LC1LF_0RA0LC_1RG0LC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22479084). vm_cast_no_check (eq_refl (Some true)). Qed.
