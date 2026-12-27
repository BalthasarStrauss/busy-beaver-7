(* BSIM7_6134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10361132926580 ops=26467876 p=12 *)
Lemma bsim_6134_00 : halts (TM_from_str "1RB---_0RC1RA_1LD1RE_1RC0LG_0RF0LB_1RD0RG_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26467892). vm_cast_no_check (eq_refl (Some true)). Qed.
