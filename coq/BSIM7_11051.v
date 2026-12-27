(* BSIM7_11051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735406963841 ops=25172760 p=12 *)
Lemma bsim_11051_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LE0RD_0RE1LD_1LA0LF_1LB1RC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
