(* BSIM7_4654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133040474101 ops=54278197 p=6 *)
Lemma bsim_4654_00 : halts (TM_from_str "1RB---_0RC0RA_1RD0RG_1LE1RC_0RF0LE_0LD1RB_1RC0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 54278213). vm_cast_no_check (eq_refl (Some true)). Qed.
