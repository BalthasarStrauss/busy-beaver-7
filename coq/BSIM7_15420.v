(* BSIM7_15420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16513534484064 ops=24609649 p=8 *)
Lemma bsim_15420_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LA0LE_1RB1LF_0LG0LC_---0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
