(* BSIM7_17009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95219482815 ops=23483063 p=12 *)
Lemma bsim_17009_00 : halts (TM_from_str "1RB1RA_1LC1RA_1LG1LD_0LE0RF_1RE1RB_1RC1RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23483079). vm_cast_no_check (eq_refl (Some true)). Qed.
