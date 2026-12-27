(* BSIM7_1975.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80064134037692 ops=28556902 p=12 *)
Lemma bsim_1975_00 : halts (TM_from_str "1RB0LG_1LC1LF_0LD0LC_1RE1RF_0RA---_1RA0RD_1LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28556918). vm_cast_no_check (eq_refl (Some true)). Qed.
