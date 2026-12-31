(* BSIM7_16885.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15650477406150 ops=23282803 p=12 *)
Lemma bsim_16885_00 : halts (TM_from_str "1RB0RC_0RC0RF_1LD1RG_0LE0LD_1RA1LD_0RG---_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23282819). vm_cast_no_check (eq_refl (Some true)). Qed.
