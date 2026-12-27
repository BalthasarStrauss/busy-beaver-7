(* BSIM7_3860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18092349669641 ops=31104580 p=12 *)
Lemma bsim_3860_00 : halts (TM_from_str "1RB1RF_1RC1LE_1RD0RA_1LB0RD_1RF0LF_1RG0LE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31104596). vm_cast_no_check (eq_refl (Some true)). Qed.
