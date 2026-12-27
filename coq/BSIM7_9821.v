(* BSIM7_9821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61130532623402 ops=43060425 p=7 *)
Lemma bsim_9821_00 : halts (TM_from_str "1RB0LA_1RC---_0RD1RC_0RE0RG_0RF1LG_1LF1RA_1RF0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 43060441). vm_cast_no_check (eq_refl (Some true)). Qed.
