(* BSIM7_6898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35968789196 ops=33648933 p=9 *)
Lemma bsim_6898_00 : halts (TM_from_str "1RB0LG_0RC0LF_0LD1RD_0RE---_1LF0RG_1LB0LA_1RE1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 33648949). vm_cast_no_check (eq_refl (Some true)). Qed.
