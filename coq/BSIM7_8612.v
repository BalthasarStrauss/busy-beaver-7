(* BSIM7_8612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21976228762 ops=32713558 p=12 *)
Lemma bsim_8612_00 : halts (TM_from_str "1RB1LD_0RC0RF_1RD0LD_1LE---_1LA1LB_1RB0RG_0LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32713574). vm_cast_no_check (eq_refl (Some true)). Qed.
