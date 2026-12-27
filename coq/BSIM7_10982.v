(* BSIM7_10982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25726980688407 ops=46444707 p=12 *)
Lemma bsim_10982_00 : halts (TM_from_str "1RB0LF_1RC0LE_0RD0LD_1RE0RA_1LB0LE_1RG0RB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46444723). vm_cast_no_check (eq_refl (Some true)). Qed.
