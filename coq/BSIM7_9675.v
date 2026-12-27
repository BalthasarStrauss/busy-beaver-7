(* BSIM7_9675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54880153732 ops=31761252 p=12 *)
Lemma bsim_9675_00 : halts (TM_from_str "1RB0LD_0RC1RG_1LC1RD_1RE0LA_1RB0RF_1LE---_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31761268). vm_cast_no_check (eq_refl (Some true)). Qed.
