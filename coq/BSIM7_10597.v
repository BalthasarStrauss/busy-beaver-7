(* BSIM7_10597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3308028264496 ops=27917845 p=7 *)
Lemma bsim_10597_00 : halts (TM_from_str "1RB0LA_0RC1RB_1RD0RF_1LE1RF_1LA0LE_0RE1RG_1RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27917861). vm_cast_no_check (eq_refl (Some true)). Qed.
