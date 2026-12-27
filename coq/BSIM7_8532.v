(* BSIM7_8532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9187305981835 ops=21617814 p=6 *)
Lemma bsim_8532_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE---_1RA0LF_1LA0LG_1LF1LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21617830). vm_cast_no_check (eq_refl (Some true)). Qed.
