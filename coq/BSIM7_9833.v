(* BSIM7_9833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56954017030116 ops=43079032 p=12 *)
Lemma bsim_9833_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RE0RC_0RA1RF_0LA1RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43079048). vm_cast_no_check (eq_refl (Some true)). Qed.
