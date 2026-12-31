(* BSIM7_18687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11435787385704 ops=24047302 p=12 *)
Lemma bsim_18687_00 : halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_0LC1LB_1LF0LG_1LA1RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24047318). vm_cast_no_check (eq_refl (Some true)). Qed.
