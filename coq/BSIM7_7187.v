(* BSIM7_7187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5330441403182 ops=33385764 p=12 *)
Lemma bsim_7187_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RG_1LA0LE_1LF0LA_0LD1LD_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33385780). vm_cast_no_check (eq_refl (Some true)). Qed.
