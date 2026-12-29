(* BSIM7_14103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16052542925489 ops=23657648 p=10 *)
Lemma bsim_14103_00 : halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_1LA1LD_1RB1RF_0RG0RA_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23657664). vm_cast_no_check (eq_refl (Some true)). Qed.
