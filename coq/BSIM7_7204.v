(* BSIM7_7204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89942666506 ops=35872085 p=12 *)
Lemma bsim_7204_00 : halts (TM_from_str "1RB0RA_1LC1RF_1LD1LB_0RE0LB_1LC1RE_0LG0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35872101). vm_cast_no_check (eq_refl (Some true)). Qed.
