(* BSIM7_9122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43380217527099 ops=27163833 p=10 *)
Lemma bsim_9122_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD1RF_0LE0LD_1RA1LD_1RE0LG_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27163849). vm_cast_no_check (eq_refl (Some true)). Qed.
