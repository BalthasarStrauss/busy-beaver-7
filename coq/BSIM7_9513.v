(* BSIM7_9513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67590238046561 ops=42607181 p=12 *)
Lemma bsim_9513_00 : halts (TM_from_str "1RB1LG_1RC0RE_1LD---_1LA0LD_1RF0RF_0RF0RB_0LD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42607197). vm_cast_no_check (eq_refl (Some true)). Qed.
