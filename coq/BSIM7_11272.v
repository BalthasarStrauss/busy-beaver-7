(* BSIM7_11272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254730451750133 ops=46794744 p=9 *)
Lemma bsim_11272_00 : halts (TM_from_str "1RB0RG_0RC0LF_1RD0RF_1LE0LE_1RB0LD_1RB1RA_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46794760). vm_cast_no_check (eq_refl (Some true)). Qed.
