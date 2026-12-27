(* BSIM7_5705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464742407125 ops=36265964 p=12 *)
Lemma bsim_5705_00 : halts (TM_from_str "1RB1RG_1RC0RA_0RD1RA_1RE1RB_1LF0LE_1LC0LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36265980). vm_cast_no_check (eq_refl (Some true)). Qed.
