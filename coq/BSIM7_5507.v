(* BSIM7_5507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68520569351376 ops=35257610 p=12 *)
Lemma bsim_5507_00 : halts (TM_from_str "1RB0RC_1LC0RG_1LB1LD_0LE1LD_1RE1RF_0LC0RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35257626). vm_cast_no_check (eq_refl (Some true)). Qed.
