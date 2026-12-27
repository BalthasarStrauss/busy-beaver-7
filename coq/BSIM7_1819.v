(* BSIM7_1819.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58237742471 ops=26550452 p=6 *)
Lemma bsim_1819_00 : halts (TM_from_str "1RB0LB_1LC0RF_0LA0RD_0RD1LE_1LA---_0RA0RG_1LF1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26550468). vm_cast_no_check (eq_refl (Some true)). Qed.
