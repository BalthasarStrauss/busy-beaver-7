(* BSIM7_12434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33965625088492 ops=21283814 p=12 *)
Lemma bsim_12434_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC1LF_1RD---_1LA0LG_1RG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21283830). vm_cast_no_check (eq_refl (Some true)). Qed.
