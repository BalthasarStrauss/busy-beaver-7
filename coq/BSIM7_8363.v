(* BSIM7_8363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47645857029 ops=39284253 p=12 *)
Lemma bsim_8363_00 : halts (TM_from_str "1RB1LG_1RC1LF_0RD---_1RE0LA_0RF0LB_1RG0LB_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39284269). vm_cast_no_check (eq_refl (Some true)). Qed.
