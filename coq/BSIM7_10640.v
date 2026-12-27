(* BSIM7_10640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44692585612105 ops=32670338 p=12 *)
Lemma bsim_10640_00 : halts (TM_from_str "1RB1RF_1LC1LE_1RD1LB_0RA1RD_1RG0RA_0RG0LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32670354). vm_cast_no_check (eq_refl (Some true)). Qed.
