(* BSIM7_8154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89060765868292 ops=37119774 p=12 *)
Lemma bsim_8154_00 : halts (TM_from_str "1RB1LE_1RC1LE_0RD0RB_1LA1RA_0LB0LF_1LG0LA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37119790). vm_cast_no_check (eq_refl (Some true)). Qed.
