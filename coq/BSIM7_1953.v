(* BSIM7_1953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84535223606870 ops=28223779 p=12 *)
Lemma bsim_1953_00 : halts (TM_from_str "1RB0LB_1LC0LF_0LA0LD_1RE0LB_0RB0RF_1RG1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28223795). vm_cast_no_check (eq_refl (Some true)). Qed.
