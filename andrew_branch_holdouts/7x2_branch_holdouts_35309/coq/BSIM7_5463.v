(* BSIM7_5463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148301830764 ops=87892321 p=10 *)
Lemma bsim_5463_00 : halts (TM_from_str "1RB1LA_1LC0RC_1LD1RC_1RF0LE_0LA0LF_1RA1RG_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87892337). vm_cast_no_check (eq_refl (Some true)). Qed.
