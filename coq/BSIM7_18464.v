(* BSIM7_18464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2434135914641 ops=23365894 p=8 *)
Lemma bsim_18464_00 : halts (TM_from_str "1RB1RA_1RC0RA_1LD0RE_0LF1LC_0RF0LC_1RG0LD_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23365910). vm_cast_no_check (eq_refl (Some true)). Qed.
