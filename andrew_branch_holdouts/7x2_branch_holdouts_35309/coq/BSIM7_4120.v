(* BSIM7_4120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75091388005829 ops=44336180 p=12 *)
Lemma bsim_4120_00 : halts (TM_from_str "1RB---_0LC0LA_1LD1LB_1LE0RE_1RF0LC_0RF0RG_1RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44336196). vm_cast_no_check (eq_refl (Some true)). Qed.
