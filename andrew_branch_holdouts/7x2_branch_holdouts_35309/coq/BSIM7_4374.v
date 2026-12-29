(* BSIM7_4374.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92699665280551 ops=48629217 p=12 *)
Lemma bsim_4374_00 : halts (TM_from_str "1RB0LG_1RC0LE_1RD1RF_1RE0RA_1LB1LE_1RA0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48629233). vm_cast_no_check (eq_refl (Some true)). Qed.
