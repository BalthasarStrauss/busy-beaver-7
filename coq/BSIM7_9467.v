(* BSIM7_9467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=429032897224753 ops=42555490 p=12 *)
Lemma bsim_9467_00 : halts (TM_from_str "1RB1RA_1LC1RG_1LB1LD_1RE0LD_0RA1RF_---0RB_1RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42555506). vm_cast_no_check (eq_refl (Some true)). Qed.
