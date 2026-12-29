(* BSIM7_13158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31343091106 ops=25625301 p=12 *)
Lemma bsim_13158_00 : halts (TM_from_str "1RB0RA_0LC1RE_1RA0LD_1LC1LF_0RD0LG_1RF0RE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25625317). vm_cast_no_check (eq_refl (Some true)). Qed.
