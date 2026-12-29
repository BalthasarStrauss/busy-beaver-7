(* BSIM7_1101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148643610254 ops=2193905 p=12 *)
Lemma bsim_1101_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1RE---_0LA1LE_1LE1LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2193921). vm_cast_no_check (eq_refl (Some true)). Qed.
