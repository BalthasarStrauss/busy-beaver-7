(* BSIM7_4417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108724315465509 ops=52438724 p=12 *)
Lemma bsim_4417_00 : halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LB0LA_0RE0RF_0LG1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52438740). vm_cast_no_check (eq_refl (Some true)). Qed.
