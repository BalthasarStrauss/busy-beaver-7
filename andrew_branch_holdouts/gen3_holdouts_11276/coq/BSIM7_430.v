(* BSIM7_430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1086496203708 ops=6165074 p=12 *)
Lemma bsim_430_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1RG0RE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6165090). vm_cast_no_check (eq_refl (Some true)). Qed.
