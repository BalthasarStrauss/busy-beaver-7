(* BSIM7_11153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71318948817006 ops=43060425 p=7 *)
Lemma bsim_11153_00 : halts (TM_from_str "1RB0LA_1LC---_1RG1RD_0RE1RD_0RF0RC_0RG1LC_1LG1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 43060441). vm_cast_no_check (eq_refl (Some true)). Qed.
