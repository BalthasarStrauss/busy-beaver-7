(* BSIM7_9577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80150096202110 ops=20996250 p=7 *)
Lemma bsim_9577_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD0RA_1LE1RF_1RC0LE_1RB0RG_1LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20996266). vm_cast_no_check (eq_refl (Some true)). Qed.
