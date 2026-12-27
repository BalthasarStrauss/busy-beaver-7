(* BSIM7_8727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57291469705967 ops=40496479 p=8 *)
Lemma bsim_8727_00 : halts (TM_from_str "1RB1LE_0RC1LE_1RD0LA_1LB1RF_0LA0RG_0RG0RD_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
