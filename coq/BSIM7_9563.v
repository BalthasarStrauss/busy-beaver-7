(* BSIM7_9563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=862017233633817 ops=42664144 p=10 *)
Lemma bsim_9563_00 : halts (TM_from_str "1RB1LE_0RC1LB_0RD0LC_1RE0LF_1LD0RB_1LA0LG_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664160). vm_cast_no_check (eq_refl (Some true)). Qed.
