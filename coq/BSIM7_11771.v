(* BSIM7_11771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14447915125997 ops=21374807 p=10 *)
Lemma bsim_11771_00 : halts (TM_from_str "1RB0LA_1LB1RC_1RE0LD_1LA0LD_0RF1RB_1RG1LG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21374823). vm_cast_no_check (eq_refl (Some true)). Qed.
