(* BSIM7_16832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53922040911 ops=23068870 p=12 *)
Lemma bsim_16832_00 : halts (TM_from_str "1RB0RE_1LC1RA_1RD0LD_0LB1LB_1RD1LF_0LE1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23068886). vm_cast_no_check (eq_refl (Some true)). Qed.
