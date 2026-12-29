(* BSIM7_13911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59897978920011 ops=23006119 p=12 *)
Lemma bsim_13911_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RE_1LA0LD_1RF0LB_0LF1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006135). vm_cast_no_check (eq_refl (Some true)). Qed.
