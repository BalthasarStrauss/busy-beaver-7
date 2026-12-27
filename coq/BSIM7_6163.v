(* BSIM7_6163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62256235494 ops=31143730 p=12 *)
Lemma bsim_6163_00 : halts (TM_from_str "1RB1RG_1LC0LD_1RB1LB_0LC0RE_1RD0RF_1LB1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31143746). vm_cast_no_check (eq_refl (Some true)). Qed.
