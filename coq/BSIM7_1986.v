(* BSIM7_1986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100288688655405 ops=28701858 p=10 *)
Lemma bsim_1986_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LG1LD_1LA0RG_0RB0RA_0RA1RA_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28701874). vm_cast_no_check (eq_refl (Some true)). Qed.
