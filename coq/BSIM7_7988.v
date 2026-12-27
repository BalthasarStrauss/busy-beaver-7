(* BSIM7_7988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89060573971146 ops=21046438 p=12 *)
Lemma bsim_7988_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RA0LD_1LE0LD_0LB0LF_1LD1LG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21046454). vm_cast_no_check (eq_refl (Some true)). Qed.
