(* BSIM7_13151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46834749440696 ops=24383771 p=12 *)
Lemma bsim_13151_00 : halts (TM_from_str "1RB0RG_0RC1RA_1RD0LA_1RE0RB_1LF1RB_1LB0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24383787). vm_cast_no_check (eq_refl (Some true)). Qed.
