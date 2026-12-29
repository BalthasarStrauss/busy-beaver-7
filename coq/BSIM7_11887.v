(* BSIM7_11887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43412056196926 ops=32553833 p=12 *)
Lemma bsim_11887_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1RB_0LE1LE_0LA1RF_1LD1LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32553849). vm_cast_no_check (eq_refl (Some true)). Qed.
