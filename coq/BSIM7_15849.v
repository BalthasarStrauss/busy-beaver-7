(* BSIM7_15849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181775309746 ops=20942614 p=10 *)
Lemma bsim_15849_00 : halts (TM_from_str "1RB0LD_0LC1RA_1RB1LC_0LE1LA_1RF0LG_0RF0RB_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20942630). vm_cast_no_check (eq_refl (Some true)). Qed.
