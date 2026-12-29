(* BSIM7_13613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49551289946639 ops=20977017 p=12 *)
Lemma bsim_13613_00 : halts (TM_from_str "1RB1RD_1LC0RD_0LA1RA_1RE0RC_1LF0LE_1LG1LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20977033). vm_cast_no_check (eq_refl (Some true)). Qed.
