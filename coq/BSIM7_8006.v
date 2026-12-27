(* BSIM7_8006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31864611178929 ops=22618185 p=12 *)
Lemma bsim_8006_00 : halts (TM_from_str "1RB1RA_0RC0RA_0RD0LE_1LE0RG_0LF1RE_1LC0LB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22618201). vm_cast_no_check (eq_refl (Some true)). Qed.
