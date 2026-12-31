(* BSIM7_16390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18095593526361 ops=21602105 p=12 *)
Lemma bsim_16390_00 : halts (TM_from_str "1RB1LE_1RC0RE_1RD1RG_1LA0RF_1LC0LE_1RD0RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21602121). vm_cast_no_check (eq_refl (Some true)). Qed.
