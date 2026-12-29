(* BSIM7_13311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32578116867972 ops=22019344 p=12 *)
Lemma bsim_13311_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD1RG_0LE---_1LA1LE_0LC1LD_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019360). vm_cast_no_check (eq_refl (Some true)). Qed.
