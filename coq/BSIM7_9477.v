(* BSIM7_9477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=893969796948682 ops=42568537 p=10 *)
Lemma bsim_9477_00 : halts (TM_from_str "1RB1LG_1RC0LE_0RD---_0RE1RD_1LF0LB_1LA0RA_1RF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42568553). vm_cast_no_check (eq_refl (Some true)). Qed.
