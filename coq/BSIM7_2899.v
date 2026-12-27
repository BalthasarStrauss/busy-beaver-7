(* BSIM7_2899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119443302060540 ops=36404110 p=12 *)
Lemma bsim_2899_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD1LB_1LE1RF_1LA0LE_0RA1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36404126). vm_cast_no_check (eq_refl (Some true)). Qed.
