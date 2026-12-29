(* BSIM7_12755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62855989946383 ops=38258806 p=12 *)
Lemma bsim_12755_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD0LE_0RE0RC_1LF0RA_1LD0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38258822). vm_cast_no_check (eq_refl (Some true)). Qed.
