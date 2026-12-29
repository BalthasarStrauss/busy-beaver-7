(* BSIM7_2338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10704681095 ops=14126263 p=8 *)
Lemma bsim_2338_00 : halts (TM_from_str "1RB---_0RC0RG_1LD0RF_1LE1RA_0LF0LB_1RB1LE_1RC0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14126279). vm_cast_no_check (eq_refl (Some true)). Qed.
