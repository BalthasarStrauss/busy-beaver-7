(* BSIM7_6386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12931562368100 ops=21987846 p=7 *)
Lemma bsim_6386_00 : halts (TM_from_str "1RB0LC_1LA0RA_1LD0RB_1RE0LD_1RG0RF_0LD---_1RA0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21987862). vm_cast_no_check (eq_refl (Some true)). Qed.
