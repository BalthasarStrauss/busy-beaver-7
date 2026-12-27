(* BSIM7_10581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52640600703 ops=25633862 p=12 *)
Lemma bsim_10581_00 : halts (TM_from_str "1RB0RG_0RC1RF_0LD0LE_1LC---_1RA1RD_1RA1LG_0RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
