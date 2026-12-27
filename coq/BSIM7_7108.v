(* BSIM7_7108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20488791156745 ops=23378621 p=12 *)
Lemma bsim_7108_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE0LD_0LF1LD_0RA1LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23378637). vm_cast_no_check (eq_refl (Some true)). Qed.
