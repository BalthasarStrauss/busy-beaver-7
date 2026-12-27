(* BSIM7_6605.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78627643127852 ops=35379571 p=12 *)
Lemma bsim_6605_00 : halts (TM_from_str "1RB0RA_0LC1RF_---1LD_1LE0LC_0LF0RF_1RA1LG_0RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35379587). vm_cast_no_check (eq_refl (Some true)). Qed.
