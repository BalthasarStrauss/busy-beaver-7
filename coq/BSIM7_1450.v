(* BSIM7_1450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76417927760912 ops=23584932 p=12 *)
Lemma bsim_1450_00 : halts (TM_from_str "1RB1RD_0RC1RD_1RD1RF_1LE1RA_0LA0LE_0RF0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23584948). vm_cast_no_check (eq_refl (Some true)). Qed.
