(* BSIM7_1731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347915 ops=25633738 p=12 *)
Lemma bsim_1731_00 : halts (TM_from_str "1RB1RE_1LC1RD_1RC0LD_0LE1LA_0RF1LF_1LG0RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.
