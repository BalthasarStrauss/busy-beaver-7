(* BSIM7_17563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535203985055 ops=24476527 p=12 *)
Lemma bsim_17563_00 : halts (TM_from_str "1RB---_1LB1RC_0RG0RD_1LE1RF_0RE0RB_1RA1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
