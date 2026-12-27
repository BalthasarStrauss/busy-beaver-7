(* BSIM7_11101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31631921093539 ops=32111641 p=12 *)
Lemma bsim_11101_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0RC_1LE1RB_1RB0LF_1LG1LG_0LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32111657). vm_cast_no_check (eq_refl (Some true)). Qed.
