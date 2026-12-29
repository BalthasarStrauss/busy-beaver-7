(* BSIM7_12288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88744739237321 ops=25022529 p=12 *)
Lemma bsim_12288_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD0LA_1LD1RA_0RB0LA_1RD0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25022545). vm_cast_no_check (eq_refl (Some true)). Qed.
