(* BSIM7_8922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73676118069 ops=41074162 p=12 *)
Lemma bsim_8922_00 : halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_---1RA_0LA1LB_0LG1RF_0RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41074178). vm_cast_no_check (eq_refl (Some true)). Qed.
