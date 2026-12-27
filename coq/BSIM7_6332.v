(* BSIM7_6332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082586028923 ops=31642926 p=12 *)
Lemma bsim_6332_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1RE_1LB0LD_1RF0RG_0RC0LC_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31642942). vm_cast_no_check (eq_refl (Some true)). Qed.
