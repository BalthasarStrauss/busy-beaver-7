(* BSIM7_14615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57925197700491 ops=25433832 p=12 *)
Lemma bsim_14615_00 : halts (TM_from_str "1RB0RF_1RC1RF_0RD0RC_1RE0LA_1LF1RG_1RA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25433848). vm_cast_no_check (eq_refl (Some true)). Qed.
