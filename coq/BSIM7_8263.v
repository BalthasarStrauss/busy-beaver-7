(* BSIM7_8263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62727624504228 ops=38696579 p=12 *)
Lemma bsim_8263_00 : halts (TM_from_str "1RB1RG_0RC1LE_0RD---_1RE1RD_1LF0RA_1LG1LF_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38696595). vm_cast_no_check (eq_refl (Some true)). Qed.
