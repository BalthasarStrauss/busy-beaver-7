(* BSIM7_15880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31015327714966 ops=24114180 p=12 *)
Lemma bsim_15880_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD---_1RE0RA_1LA0LE_0RG1LA_0LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24114196). vm_cast_no_check (eq_refl (Some true)). Qed.
