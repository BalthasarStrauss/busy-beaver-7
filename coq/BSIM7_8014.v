(* BSIM7_8014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56791382336 ops=23486897 p=12 *)
Lemma bsim_8014_00 : halts (TM_from_str "1RB1LG_1RC0RF_1RD0RB_1LE1RG_1LA1LE_---0LB_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23486913). vm_cast_no_check (eq_refl (Some true)). Qed.
