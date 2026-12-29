(* BSIM7_12006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26466793619 ops=29346680 p=12 *)
Lemma bsim_12006_00 : halts (TM_from_str "1RB0RF_1LC1RB_1RA0LD_0LE1LD_0RB1LG_0LC0RB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29346696). vm_cast_no_check (eq_refl (Some true)). Qed.
