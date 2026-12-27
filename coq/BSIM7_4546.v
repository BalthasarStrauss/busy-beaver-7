(* BSIM7_4546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=655454652380 ops=24390737 p=9 *)
Lemma bsim_4546_00 : halts (TM_from_str "1RB0RF_1RC0LE_0RD0LG_1RE0LA_1LB1LF_0LB1RG_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24390753). vm_cast_no_check (eq_refl (Some true)). Qed.
