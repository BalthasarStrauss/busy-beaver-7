(* BSIM7_16848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29630077728599 ops=23138894 p=12 *)
Lemma bsim_16848_00 : halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE---_0LF0LB_1RG0LA_0RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23138910). vm_cast_no_check (eq_refl (Some true)). Qed.
