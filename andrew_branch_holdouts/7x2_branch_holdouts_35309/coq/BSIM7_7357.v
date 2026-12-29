(* BSIM7_7357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3182575787808368 ops=283715633 p=12 *)
Lemma bsim_7357_00 : halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB0LA_0RE0RF_1RB1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 283715649). vm_cast_no_check (eq_refl (Some true)). Qed.
