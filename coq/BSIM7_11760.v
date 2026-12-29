(* BSIM7_11760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89448981140807 ops=28870209 p=12 *)
Lemma bsim_11760_00 : halts (TM_from_str "1RB1RE_0RC0RD_1LD---_1LA0RA_1RG0LF_1RA1LE_0LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28870225). vm_cast_no_check (eq_refl (Some true)). Qed.
