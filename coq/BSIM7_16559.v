(* BSIM7_16559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1911576122581 ops=21062772 p=7 *)
Lemma bsim_16559_00 : halts (TM_from_str "1RB1RG_1LB0RC_---1RD_1RE0RF_0RF0LE_1LG0RA_1LA1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21062788). vm_cast_no_check (eq_refl (Some true)). Qed.
