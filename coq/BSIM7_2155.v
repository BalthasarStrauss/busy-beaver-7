(* BSIM7_2155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=723173773963 ops=30509256 p=4 *)
Lemma bsim_2155_00 : halts (TM_from_str "1RB0RF_1RC0RF_0RD0RG_1LE---_1LF0RA_1RE0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 30509272). vm_cast_no_check (eq_refl (Some true)). Qed.
