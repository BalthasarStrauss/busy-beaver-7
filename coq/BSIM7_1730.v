(* BSIM7_1730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347897 ops=25633738 p=12 *)
Lemma bsim_1730_00 : halts (TM_from_str "1RB1RD_1LC1RG_1LE0RA_0RC1LC_1LF---_1RF0LG_0LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.
