(* BSIM7_6632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16137833568 ops=152795467 p=12 *)
Lemma bsim_6632_00 : halts (TM_from_str "1RB1LA_0RC1RD_0RD0RF_1LE0RB_0LE1LA_0RE0RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 152795483). vm_cast_no_check (eq_refl (Some true)). Qed.
