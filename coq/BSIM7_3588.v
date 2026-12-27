(* BSIM7_3588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68818831201436 ops=37238208 p=12 *)
Lemma bsim_3588_00 : halts (TM_from_str "1RB1RF_1RC---_1LD1RF_0LA1LE_0RF0LE_1LC0RG_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37238224). vm_cast_no_check (eq_refl (Some true)). Qed.
