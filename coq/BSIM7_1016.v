(* BSIM7_1016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92255449943624 ops=37534920 p=7 *)
Lemma bsim_1016_00 : halts (TM_from_str "1RB1RA_0RC0RA_0LD1RC_1LE0LF_1RC1LD_1RD1LG_---0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37534936). vm_cast_no_check (eq_refl (Some true)). Qed.
