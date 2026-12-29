(* BSIM7_7617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13116645495 ops=411081879 p=12 *)
Lemma bsim_7617_00 : halts (TM_from_str "1RB1LF_0RC0LA_1RD0RG_1LE1RB_0LF0LD_0RC0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 411081895). vm_cast_no_check (eq_refl (Some true)). Qed.
