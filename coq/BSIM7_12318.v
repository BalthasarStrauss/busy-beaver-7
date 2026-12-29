(* BSIM7_12318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51454342176532 ops=27453929 p=7 *)
Lemma bsim_12318_00 : halts (TM_from_str "1RB1RG_0RC1LD_0LD1LC_1RE0LC_1LF---_0LB0RA_1RF0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27453945). vm_cast_no_check (eq_refl (Some true)). Qed.
