(* BSIM7_15983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27763652601891 ops=22804512 p=8 *)
Lemma bsim_15983_00 : halts (TM_from_str "1RB1RA_1LC1RC_1RD0RC_1RE1RG_1LF0LE_0RD0LF_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22804528). vm_cast_no_check (eq_refl (Some true)). Qed.
