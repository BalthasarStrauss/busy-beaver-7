(* BSIM7_16645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40491220826 ops=22598184 p=12 *)
Lemma bsim_16645_00 : halts (TM_from_str "1RB1LE_0RC1RC_0RD1LC_1LD1RA_---0LF_0LA0LG_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22598200). vm_cast_no_check (eq_refl (Some true)). Qed.
