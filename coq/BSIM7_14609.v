(* BSIM7_14609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78762407994 ops=25404031 p=12 *)
Lemma bsim_14609_00 : halts (TM_from_str "1RB0RE_0LC0RF_1LD1LC_1RA1LB_0RG0LD_0LD1LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25404047). vm_cast_no_check (eq_refl (Some true)). Qed.
