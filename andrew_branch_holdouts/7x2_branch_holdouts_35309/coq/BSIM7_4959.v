(* BSIM7_4959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698296062141 ops=69803168 p=12 *)
Lemma bsim_4959_00 : halts (TM_from_str "1RB1RC_1LA---_1LD0RC_0RA1LE_0LF0LG_0LA0RG_1LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69803184). vm_cast_no_check (eq_refl (Some true)). Qed.
