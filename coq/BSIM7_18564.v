(* BSIM7_18564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468525709349 ops=23570710 p=12 *)
Lemma bsim_18564_00 : halts (TM_from_str "1RB0LA_1RC---_0RD0LE_1LE1RF_1LC0LE_1RF0LG_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
