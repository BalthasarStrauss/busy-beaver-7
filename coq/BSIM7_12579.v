(* BSIM7_12579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4295106749527 ops=40557371 p=8 *)
Lemma bsim_12579_00 : halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_1LE0RG_0LG1RF_---1LG_0RA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40557387). vm_cast_no_check (eq_refl (Some true)). Qed.
