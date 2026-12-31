(* BSIM7_18356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94471498782108 ops=22354792 p=12 *)
Lemma bsim_18356_00 : halts (TM_from_str "1RB0LB_1LA0RC_1LD1RC_1LE0LF_1LA0LC_0LG0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22354808). vm_cast_no_check (eq_refl (Some true)). Qed.
