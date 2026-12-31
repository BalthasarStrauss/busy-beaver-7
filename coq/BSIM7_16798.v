(* BSIM7_16798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72486884744 ops=22234326 p=12 *)
Lemma bsim_16798_00 : halts (TM_from_str "1RB0RG_0RC1LD_0LD1RE_1LB1RF_0RA1RC_---0RA_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234342). vm_cast_no_check (eq_refl (Some true)). Qed.
