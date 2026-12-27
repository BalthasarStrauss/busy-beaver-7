(* BSIM7_10306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21284425293344 ops=43988152 p=12 *)
Lemma bsim_10306_00 : halts (TM_from_str "1RB0LC_1LA0RD_0LB0LA_1RE---_1RF0LA_1RG0LB_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43988168). vm_cast_no_check (eq_refl (Some true)). Qed.
