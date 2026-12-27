(* BSIM7_3139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222252639532715 ops=37776359 p=12 *)
Lemma bsim_3139_00 : halts (TM_from_str "1RB1LE_1RC---_0LD0RF_1LB0LA_0LA1LE_1RG0RD_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37776375). vm_cast_no_check (eq_refl (Some true)). Qed.
