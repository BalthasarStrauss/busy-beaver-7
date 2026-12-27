(* BSIM7_5884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49837023677501 ops=36865685 p=12 *)
Lemma bsim_5884_00 : halts (TM_from_str "1RB1LB_0LC0RF_0LB1LD_1RE1LD_---1RF_1RG0RA_1LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865701). vm_cast_no_check (eq_refl (Some true)). Qed.
