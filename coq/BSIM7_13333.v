(* BSIM7_13333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108580929688 ops=23595702 p=12 *)
Lemma bsim_13333_00 : halts (TM_from_str "1RB0RA_0LC0LD_1RC1LD_1LE1RA_1RF0LB_0RG1RE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23595718). vm_cast_no_check (eq_refl (Some true)). Qed.
