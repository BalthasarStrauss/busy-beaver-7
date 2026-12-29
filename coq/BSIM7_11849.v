(* BSIM7_11849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83130638098433 ops=29958575 p=12 *)
Lemma bsim_11849_00 : halts (TM_from_str "1RB1RG_1LC0RA_1RB1LD_1RE---_1LB1LF_1LG0LE_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29958591). vm_cast_no_check (eq_refl (Some true)). Qed.
