(* BSIM7_1292.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1292) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=641825517172409 ops=108984809 p=12 *)
Lemma bsim_1292_00 : halts (TM_from_str "1RB0LD_0RC1RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 108984825). vm_cast_no_check (eq_refl (Some true)). Qed.
