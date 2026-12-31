(* BSIM7_15711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83990407487483 ops=27184518 p=12 *)
Lemma bsim_15711_00 : halts (TM_from_str "1RB1LE_0RC1LD_1LC0RB_0LA1RF_1RE0LD_1RG---_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27184534). vm_cast_no_check (eq_refl (Some true)). Qed.
