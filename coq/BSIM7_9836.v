(* BSIM7_9836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84274384893 ops=43080938 p=6 *)
Lemma bsim_9836_00 : halts (TM_from_str "1RB0LG_1RC1RF_1LD1RG_1LF0LE_---0LD_0RA0LF_1RF0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43080954). vm_cast_no_check (eq_refl (Some true)). Qed.
