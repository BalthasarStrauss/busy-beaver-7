(* BSIM7_6446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6144042247576 ops=29728213 p=12 *)
Lemma bsim_6446_00 : halts (TM_from_str "1RB1RG_0LC0RC_1RD0RC_1LE0RA_0LF0LD_1RA0LD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29728229). vm_cast_no_check (eq_refl (Some true)). Qed.
