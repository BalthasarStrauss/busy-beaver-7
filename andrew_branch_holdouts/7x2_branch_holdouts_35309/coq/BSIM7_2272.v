(* BSIM7_2272.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5793746551172 ops=12156802 p=12 *)
Lemma bsim_2272_00 : halts (TM_from_str "1RB0RC_1RC0LG_1RD0LF_1RE1RA_1RF0RB_1LC1LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 12156818). vm_cast_no_check (eq_refl (Some true)). Qed.
