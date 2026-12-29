(* BSIM7_13136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54154899450488 ops=23173697 p=12 *)
Lemma bsim_13136_00 : halts (TM_from_str "1RB0RF_1LC0LG_0LG0LD_1LE1LC_1RA0RB_0RE---_0LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23173713). vm_cast_no_check (eq_refl (Some true)). Qed.
