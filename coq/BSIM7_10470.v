(* BSIM7_10470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9748930614784 ops=44642286 p=12 *)
Lemma bsim_10470_00 : halts (TM_from_str "1RB1RG_1LC0RA_0RB0LD_1LE0LB_1RF0LB_1LD1RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44642302). vm_cast_no_check (eq_refl (Some true)). Qed.
