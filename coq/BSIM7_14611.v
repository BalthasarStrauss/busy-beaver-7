(* BSIM7_14611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59090963562 ops=25404031 p=12 *)
Lemma bsim_14611_00 : halts (TM_from_str "1RB1LF_0LC1RA_1LD1LC_1RE1LB_1RB0RF_0RG0LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25404047). vm_cast_no_check (eq_refl (Some true)). Qed.
