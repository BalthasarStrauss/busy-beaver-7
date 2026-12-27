(* BSIM7_7869.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72929608766 ops=32821905 p=6 *)
Lemma bsim_7869_00 : halts (TM_from_str "1RB1LE_0LC0RA_1LE1RD_1RC1RA_0RF0LE_0LC1RG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32821921). vm_cast_no_check (eq_refl (Some true)). Qed.
