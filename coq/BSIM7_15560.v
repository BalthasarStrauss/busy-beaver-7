(* BSIM7_15560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53703015140205 ops=22882803 p=12 *)
Lemma bsim_15560_00 : halts (TM_from_str "1RB0LD_1LC0RB_1RC1LD_0LE0RF_1LA1LG_---1RB_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22882819). vm_cast_no_check (eq_refl (Some true)). Qed.
