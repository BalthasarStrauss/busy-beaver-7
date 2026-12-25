(* BSIM7_1140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116761367316235 ops=21747963 p=12 *)
Lemma bsim_1140_00 : halts (TM_from_str "1RB1RF_1LC1LF_0RD1LB_0RA0LE_1RE1RC_---0LG_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21747979). vm_cast_no_check (eq_refl (Some true)). Qed.
