(* BSIM7_11845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90438919859394 ops=29750354 p=12 *)
Lemma bsim_11845_00 : halts (TM_from_str "1RB1RE_0LC0RA_1LG1LD_0LE1LF_1RA1RB_1LD0LB_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29750370). vm_cast_no_check (eq_refl (Some true)). Qed.
