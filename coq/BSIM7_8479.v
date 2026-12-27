(* BSIM7_8479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19166665597 ops=40084970 p=11 *)
Lemma bsim_8479_00 : halts (TM_from_str "1RB0RF_0RC1LG_1RD0LG_0RE0RB_1LF0RA_1LB1LG_0LA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 40084986). vm_cast_no_check (eq_refl (Some true)). Qed.
