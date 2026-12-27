(* BSIM7_2205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224889 ops=31033373 p=12 *)
Lemma bsim_2205_00 : halts (TM_from_str "1RB1RC_0LC1RA_0RA1LD_1LE0LF_0RB1LB_1LG1LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033389). vm_cast_no_check (eq_refl (Some true)). Qed.
