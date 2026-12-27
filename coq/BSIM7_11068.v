(* BSIM7_11068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136512981898308 ops=27693904 p=12 *)
Lemma bsim_11068_00 : halts (TM_from_str "1RB1LE_0RC0RD_0LD1RF_1LE1LG_1RA0LE_0RA0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27693920). vm_cast_no_check (eq_refl (Some true)). Qed.
