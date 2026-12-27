(* BSIM7_9652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84155107497791 ops=28897079 p=12 *)
Lemma bsim_9652_00 : halts (TM_from_str "1RB0LD_1LC0LA_1RA1LB_1LC1LE_1RE0RF_0RG---_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28897095). vm_cast_no_check (eq_refl (Some true)). Qed.
