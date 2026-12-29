(* BSIM7_3859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41236365530 ops=34849677 p=12 *)
Lemma bsim_3859_00 : halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB0RG_1LD1LE_0LC1RF_0LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34849693). vm_cast_no_check (eq_refl (Some true)). Qed.
