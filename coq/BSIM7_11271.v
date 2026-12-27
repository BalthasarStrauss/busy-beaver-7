(* BSIM7_11271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227916710487199 ops=46794744 p=9 *)
Lemma bsim_11271_00 : halts (TM_from_str "1RB0RF_0RC1RB_1RD0RA_1LE0LE_1RB0LD_1LE1RG_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46794760). vm_cast_no_check (eq_refl (Some true)). Qed.
