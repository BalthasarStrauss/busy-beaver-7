(* BSIM7_7407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21985198493 ops=21347051 p=10 *)
Lemma bsim_7407_00 : halts (TM_from_str "1RB1LF_0LC1RA_0RG0LD_1LE1LD_1LF---_1LC0RB_1LA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21347067). vm_cast_no_check (eq_refl (Some true)). Qed.
