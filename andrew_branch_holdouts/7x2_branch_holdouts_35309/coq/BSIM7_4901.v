(* BSIM7_4901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114970334364 ops=66558203 p=12 *)
Lemma bsim_4901_00 : halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LA0RC_0LA1LG_1RC1LA_0RG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66558219). vm_cast_no_check (eq_refl (Some true)). Qed.
