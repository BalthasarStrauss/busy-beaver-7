(* BSIM7_8091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2096624856936 ops=35185786 p=12 *)
Lemma bsim_8091_00 : halts (TM_from_str "1RB0LA_1LC1RE_1LD0LB_1LA0RA_0RF0RD_0RG1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35185802). vm_cast_no_check (eq_refl (Some true)). Qed.
