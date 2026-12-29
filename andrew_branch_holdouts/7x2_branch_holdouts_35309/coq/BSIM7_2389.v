(* BSIM7_2389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44269036016 ops=15339057 p=8 *)
Lemma bsim_2389_00 : halts (TM_from_str "1RB0LE_0LC0RE_1LA0LD_1LC1LF_0RF0RA_0LG0RB_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 15339073). vm_cast_no_check (eq_refl (Some true)). Qed.
