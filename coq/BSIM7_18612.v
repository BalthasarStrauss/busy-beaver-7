(* BSIM7_18612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89350953851922 ops=23888965 p=12 *)
Lemma bsim_18612_00 : halts (TM_from_str "1RB0RC_1LA0RD_1RE1LD_0LC0LD_1RA0RF_1RB1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23888981). vm_cast_no_check (eq_refl (Some true)). Qed.
