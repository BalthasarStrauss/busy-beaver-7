(* BSIM7_15000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72221512397 ops=26164531 p=12 *)
Lemma bsim_15000_00 : halts (TM_from_str "1RB1RD_1LC1LE_1RD0LB_0LF0RA_---1LD_1RF0RG_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.
