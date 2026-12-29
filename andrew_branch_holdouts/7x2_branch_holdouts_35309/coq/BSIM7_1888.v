(* BSIM7_1888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574313696377 ops=7241681 p=12 *)
Lemma bsim_1888_00 : halts (TM_from_str "1RB1RF_1RC---_0LD1RA_1LG0RE_1RF0RG_1RD1LE_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7241697). vm_cast_no_check (eq_refl (Some true)). Qed.
