(* BSIM7_17175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000738908241 ops=23926433 p=12 *)
Lemma bsim_17175_00 : halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_0LE0LD_1RF1RB_0RC1LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926449). vm_cast_no_check (eq_refl (Some true)). Qed.
