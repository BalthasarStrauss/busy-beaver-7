(* BSIM7_6743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62256235494 ops=31143730 p=12 *)
Lemma bsim_6743_00 : halts (TM_from_str "1RB1LB_1LA0LC_0LA0RD_1RC0RE_1LB1RF_1RB1RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31143746). vm_cast_no_check (eq_refl (Some true)). Qed.
