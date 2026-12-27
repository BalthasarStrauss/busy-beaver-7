(* BSIM7_3386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28571401226471 ops=38763591 p=10 *)
Lemma bsim_3386_00 : halts (TM_from_str "1RB1RD_1LC1RA_1LD1RA_1LE0RB_1LF0LD_1RB1LG_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38763607). vm_cast_no_check (eq_refl (Some true)). Qed.
