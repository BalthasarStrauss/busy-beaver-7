(* BSIM7_18250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50984461906 ops=22316822 p=12 *)
Lemma bsim_18250_00 : halts (TM_from_str "1RB0RC_1LC1RA_0LD1LC_1LE1LA_1RF0RG_---0RE_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22316838). vm_cast_no_check (eq_refl (Some true)). Qed.
