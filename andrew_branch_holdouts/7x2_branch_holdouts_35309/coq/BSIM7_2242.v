(* BSIM7_2242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14346091714806 ops=11664943 p=8 *)
Lemma bsim_2242_00 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA1RB_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 11664959). vm_cast_no_check (eq_refl (Some true)). Qed.
