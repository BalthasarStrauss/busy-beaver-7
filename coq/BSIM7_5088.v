(* BSIM7_5088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13233640228199 ops=21389045 p=7 *)
Lemma bsim_5088_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0RA_0RE0LG_1LF0RF_0LG0LF_1RA1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21389061). vm_cast_no_check (eq_refl (Some true)). Qed.
