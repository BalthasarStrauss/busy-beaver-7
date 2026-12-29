(* BSIM7_12023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183834423064505 ops=31515381 p=12 *)
Lemma bsim_12023_00 : halts (TM_from_str "1RB0RD_1RC1RD_1LB---_1RE1LE_1RA0LF_1LA1LG_0LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31515397). vm_cast_no_check (eq_refl (Some true)). Qed.
