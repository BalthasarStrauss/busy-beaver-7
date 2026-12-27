(* BSIM7_9179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160735084828 ops=34783099 p=12 *)
Lemma bsim_9179_00 : halts (TM_from_str "1RB0RF_0LC0RA_---1LD_0LE0LG_1RA1RF_1LD1RF_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34783115). vm_cast_no_check (eq_refl (Some true)). Qed.
