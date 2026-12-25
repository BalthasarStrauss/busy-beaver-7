(* BSIM7_409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214505304051701 ops=58284688 p=12 *)
Lemma bsim_409_00 : halts (TM_from_str "1RB0RC_0LA0LD_1LD0RF_1RE0LB_0RB1RC_0RD1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58284704). vm_cast_no_check (eq_refl (Some true)). Qed.
