(* BSIM7_9933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121425353220812 ops=43396188 p=6 *)
Lemma bsim_9933_00 : halts (TM_from_str "1RB---_1RC0LE_1RD0RC_1RE0RF_1LB0LE_1RG0LA_0RC1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43396204). vm_cast_no_check (eq_refl (Some true)). Qed.
