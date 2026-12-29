(* BSIM7_12678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18160629649767 ops=27946091 p=4 *)
Lemma bsim_12678_00 : halts (TM_from_str "1RB0LC_1LA0RF_1LD1RE_1LE1LG_1LA0LG_1LB0RB_1RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27946107). vm_cast_no_check (eq_refl (Some true)). Qed.
