(* BSIM7_9921.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53915517355954 ops=43345661 p=12 *)
Lemma bsim_9921_00 : halts (TM_from_str "1RB1RF_0RC1RF_1LD1RD_1LE0LG_0LF0LC_1RA0RF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43345677). vm_cast_no_check (eq_refl (Some true)). Qed.
