(* BSIM7_2943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30407673168 ops=23046031 p=12 *)
Lemma bsim_2943_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_1RE0LE_0RB0RC_1LF0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23046047). vm_cast_no_check (eq_refl (Some true)). Qed.
