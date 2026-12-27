(* BSIM7_9339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102467007827 ops=41907594 p=12 *)
Lemma bsim_9339_00 : halts (TM_from_str "1RB1RF_1LC1LD_1RE0LD_1LB0RG_0RD1RF_---1RA_1LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41907610). vm_cast_no_check (eq_refl (Some true)). Qed.
